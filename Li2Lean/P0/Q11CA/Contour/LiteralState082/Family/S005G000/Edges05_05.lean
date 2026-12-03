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

def q11EdgeS005G000082P05U : Rat := ((163880714505467088293 : Rat) / 229797147380543222500)
def q11EdgeS005G000082P05LogArgument : Rat := ((87120731645932834845201802251403457653849 : Rat) / 52806728944235102826185559190684506250000)
def q11EdgeS005G000082P05AtanArgument : Rat := ((163880714505467088293 : Rat) / 245486950893750000000)
theorem q11EdgeS005G000082P05U_exact : q11EdgeS005G000082X - pinnedEdge 5 = q11EdgeS005G000082P05U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (28 : Int) * 459594294761086445000) * (229797147380543222500 : Int) = (163880714505467088293 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 5) = N3.frac (163880714505467088293) (229797147380543222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P05U = N3.frac (163880714505467088293) (229797147380543222500) := by simp only [q11EdgeS005G000082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (163880714505467088293 : Int) * 229797147380543222500 = (163880714505467088293 : Int) * 229797147380543222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 5) = q11EdgeS005G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P05LogArgument_exact : q11EdgeS005G000082P05U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P05LogArgument := by
  have hBridge1 : q11EdgeS005G000082P05U = N3.frac (163880714505467088293) (229797147380543222500) := by simp only [q11EdgeS005G000082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (163880714505467088293 : Int) * (163880714505467088293 : Int) * (52806728944235102826185559190684506250000 : Int) = (26856888586822410921412739751403457653849 : Int) * 229797147380543222500 * 229797147380543222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05U * q11EdgeS005G000082P05U) = N3.frac (26856888586822410921412739751403457653849) (52806728944235102826185559190684506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05U ^ 2) = (q11EdgeS005G000082P05U * q11EdgeS005G000082P05U) := pow_two q11EdgeS005G000082P05U
  have hBridge8 : (q11EdgeS005G000082P05U ^ 2) = N3.frac (26856888586822410921412739751403457653849) (52806728944235102826185559190684506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * (98194780357500000 : Int) * (8449076631077616452189689470509521 : Int) = (9642214889457667827806250000000000 : Int) * 91918858952217289 * 91918858952217289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G000082Y * q11EdgeS005G000082Y) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G000082Y ^ 2) = (q11EdgeS005G000082Y * q11EdgeS005G000082Y) := pow_two q11EdgeS005G000082Y
  have hBridge16 : (q11EdgeS005G000082Y ^ 2) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := hBridge15.trans hBridge14
  have hInt17 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((26856888586822410921412739751403457653849 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 52806728944235102826185559190684506250000) * (52806728944235102826185559190684506250000 : Int) = (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P05U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P05LogArgument = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 = (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P05U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P05AtanArgument_exact : q11EdgeS005G000082P05U / q11EdgeS005G000082Y = q11EdgeS005G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P05U = N3.frac (163880714505467088293) (229797147380543222500) := by simp only [q11EdgeS005G000082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (163880714505467088293 : Int) * 91918858952217289 * (245486950893750000000 : Int) = (163880714505467088293 : Int) * 229797147380543222500 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05U / q11EdgeS005G000082Y) = N3.frac (163880714505467088293) (245486950893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P05AtanArgument = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (163880714505467088293 : Int) * 245486950893750000000 = (163880714505467088293 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P05U / q11EdgeS005G000082Y) = q11EdgeS005G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P05LogK : Int := 1
def q11EdgeS005G000082P05LogDown : Rat := ((906989122221 : Rat) / 1099511627776)
def q11EdgeS005G000082P05LogUp : Rat := ((453494561111 : Rat) / 549755813888)
def q11EdgeS005G000082P05LogY : Rat := ((-192522505555 : Rat) / 2006500749997)
theorem q11EdgeS005G000082P05LogK_exact : logRed q11EdgeS005G000082P05LogArgument = q11EdgeS005G000082P05LogK := by
  have hBridge1 : q11EdgeS005G000082P05LogArgument = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (52806728944235102826185559190684506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-26044515756847091688354885308169187851351 : Int) * 87120731645932834845201802251403457653849 + (42968335919777754316132595593479152114212 : Int) * 52806728944235102826185559190684506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P05LogArgument.num = (87120731645932834845201802251403457653849 : Int) ∧ q11EdgeS005G000082P05LogArgument.den = (52806728944235102826185559190684506250000 : Nat) := N3.canonical hInt2 (-26044515756847091688354885308169187851351) (42968335919777754316132595593479152114212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 87120731645932834845201802251403457653849 := by decide +kernel
  have hInt6 : (87120731645932834845201802251403457653849 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 87120731645932834845201802251403457653849 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52806728944235102826185559190684506250000 := by decide +kernel
  have hInt9 : (52806728944235102826185559190684506250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 52806728944235102826185559190684506250000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (105613457888470205652371118381369012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87120731645932834845201802251403457653849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P05LogArgument / pow2z (1 : Int)) = N3.frac (87120731645932834845201802251403457653849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (105613457888470205652371118381369012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (87120731645932834845201802251403457653849 : Int) * 3 ≤ (4 : Int) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (105613457888470205652371118381369012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 105613457888470205652371118381369012500000 ≤ (87120731645932834845201802251403457653849 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 87120731645932834845201802251403457653849 : Int) - (Nat.log2 52806728944235102826185559190684506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G000082P05LogDown_exact : rdn (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK) = q11EdgeS005G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogArgument = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105613457888470205652371118381369012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87120731645932834845201802251403457653849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK) = N3.frac (87120731645932834845201802251403457653849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105613457888470205652371118381369012500000 : Nat) := by decide +kernel
  have hInt17 : (906989122221 : Int) * 105613457888470205652371118381369012500000 ≤ (87120731645932834845201802251403457653849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (87120731645932834845201802251403457653849 : Int) * 1099511627776 < ((906989122221 : Int)+1) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK)) = N3.frac (906989122221) 1099511627776 := root129_rdn_cert (906989122221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P05LogDown = N3.frac (906989122221) (1099511627776) := by simp only [q11EdgeS005G000082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (906989122221 : Int) * 1099511627776 = (906989122221 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK)) = q11EdgeS005G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P05LogUp_exact : rup (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK) = q11EdgeS005G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogArgument = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105613457888470205652371118381369012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87120731645932834845201802251403457653849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (87120731645932834845201802251403457653849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK) = N3.frac (87120731645932834845201802251403457653849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105613457888470205652371118381369012500000 : Nat) := by decide +kernel
  have hInt17 : ((906989122222 : Int)-1) * 105613457888470205652371118381369012500000 < (87120731645932834845201802251403457653849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (87120731645932834845201802251403457653849 : Int) * 1099511627776 ≤ (906989122222 : Int) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK)) = N3.frac (906989122222) 1099511627776 := root129_rup_cert (906989122222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P05LogUp = N3.frac (453494561111) (549755813888) := by simp only [q11EdgeS005G000082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (906989122222 : Int) * 549755813888 = (453494561111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P05LogArgument / pow2z q11EdgeS005G000082P05LogK)) = q11EdgeS005G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P05LogY_exact : logCoordinate q11EdgeS005G000082P05LogDown = q11EdgeS005G000082P05LogY := by
  have hBridge1 : q11EdgeS005G000082P05LogDown = N3.frac (906989122221) (1099511627776) := by simp only [q11EdgeS005G000082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((906989122221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-192522505555 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P05LogDown - (1 : Rat)) = N3.frac (-192522505555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((906989122221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2006500749997 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P05LogDown + (1 : Rat)) = N3.frac (2006500749997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-192522505555 : Int) * 1099511627776 * (2006500749997 : Int) = (-192522505555 : Int) * 1099511627776 * (2006500749997 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P05LogDown - (1 : Rat)) / (q11EdgeS005G000082P05LogDown + (1 : Rat))) = N3.frac (-192522505555) (2006500749997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P05LogDown = ((q11EdgeS005G000082P05LogDown - (1 : Rat)) / (q11EdgeS005G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P05LogDown = N3.frac (-192522505555) (2006500749997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-192522505555 : Int) * 2006500749997 = (-192522505555 : Int) * 2006500749997 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P05LogDown = q11EdgeS005G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P05LogH0 : Rat := ((735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732 : Rat) / 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957)
def q11EdgeS005G000082P05LogH1 : Rat := ((61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151 : Rat) / 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773)
def q11EdgeS005G000082P05LogH2 : Rat := ((45523557869006588740040456380006842490555095262558364948482863477208441855072 : Rat) / 226120114843116814380389154895629610401461908000182423033506675079343525025985)
def q11EdgeS005G000082P05LogH3 : Rat := ((1616271879808786642924269503188821099702016662858719 : Rat) / 11232865020389883336068009778215608172875332867056133)
def q11EdgeS005G000082P05LogH4 : Rat := ((44620082093430333503222324 : Rat) / 398578480714113826054500891)
def q11EdgeS005G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P05LogP1 : Rat := ((37064915145175005858025 : Rat) / 4026045259738523495500009)
def q11EdgeS005G000082P05LogP2 : Rat := ((1373807934719023525580179711627593066456900625 : Rat) / 16209040433463035116981255091220213813672919000081)
def q11EdgeS005G000082P05LogP3 : Rat := ((50920074526128730829265153804711626735182451459183296365560283765625 : Rat) / 65258330402053914684094994197872903434765341414194061481531507959406500729)
def q11EdgeS005G000082P05LogP4 : Rat := ((1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625 : Rat) / 262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561)
def q11EdgeS005G000082P05LogP5 : Rat := ((69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625 : Rat) / 1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049)
def q11EdgeS005G000082P05LogP6 : Rat := ((2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625 : Rat) / 4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441)
theorem q11EdgeS005G000082P05LogH6_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 6 0 = q11EdgeS005G000082P05LogH6 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P05LogH5_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 5 1 = q11EdgeS005G000082P05LogH5 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4026045259738523495500009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH6)) = q11EdgeS005G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 5 0 q11EdgeS005G000082P05LogH6 q11EdgeS005G000082P05LogH5 q11EdgeS005G000082P05LogH6_exact hBridge32
theorem q11EdgeS005G000082P05LogH4_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 4 2 = q11EdgeS005G000082P05LogH4 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH4 = N3.frac (44620082093430333503222324) (398578480714113826054500891) := by simp only [q11EdgeS005G000082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44286497857123758450500099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (1 : Int) * (44286497857123758450500099 : Int) = (37064915145175005858025 : Int) * 4026045259738523495500009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH5) = N3.frac (37064915145175005858025) (44286497857123758450500099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44286497857123758450500099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (398578480714113826054500891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44286497857123758450500099 + (37064915145175005858025 : Int) * 9) * (398578480714113826054500891 : Int) = (44620082093430333503222324 : Int) * 9 * 44286497857123758450500099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH5)) = N3.frac (44620082093430333503222324) (398578480714113826054500891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398578480714113826054500891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (398578480714113826054500891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44620082093430333503222324 : Int) * 398578480714113826054500891 = (44620082093430333503222324 : Int) * 398578480714113826054500891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH5)) = q11EdgeS005G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 4 1 q11EdgeS005G000082P05LogH5 q11EdgeS005G000082P05LogH4 q11EdgeS005G000082P05LogH5_exact hBridge32
theorem q11EdgeS005G000082P05LogH3_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 3 3 = q11EdgeS005G000082P05LogH3 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH3 = N3.frac (1616271879808786642924269503188821099702016662858719) (11232865020389883336068009778215608172875332867056133) := by simp only [q11EdgeS005G000082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH4 = N3.frac (44620082093430333503222324) (398578480714113826054500891) := by simp only [q11EdgeS005G000082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (398578480714113826054500891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1604695002912840476581144254030801167553618981008019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (44620082093430333503222324 : Int) * (1604695002912840476581144254030801167553618981008019 : Int) = (1653839556563738049017892736859990306913954550100 : Int) * 4026045259738523495500009 * 398578480714113826054500891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH4) = N3.frac (1653839556563738049017892736859990306913954550100) (1604695002912840476581144254030801167553618981008019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1604695002912840476581144254030801167553618981008019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11232865020389883336068009778215608172875332867056133 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1604695002912840476581144254030801167553618981008019 + (1653839556563738049017892736859990306913954550100 : Int) * 7) * (11232865020389883336068009778215608172875332867056133 : Int) = (1616271879808786642924269503188821099702016662858719 : Int) * 7 * 1604695002912840476581144254030801167553618981008019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH4)) = N3.frac (1616271879808786642924269503188821099702016662858719) (11232865020389883336068009778215608172875332867056133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11232865020389883336068009778215608172875332867056133 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11232865020389883336068009778215608172875332867056133 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1616271879808786642924269503188821099702016662858719 : Int) * 11232865020389883336068009778215608172875332867056133 = (1616271879808786642924269503188821099702016662858719 : Int) * 11232865020389883336068009778215608172875332867056133 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH4)) = q11EdgeS005G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 3 2 q11EdgeS005G000082P05LogH4 q11EdgeS005G000082P05LogH3 q11EdgeS005G000082P05LogH4_exact hBridge32
theorem q11EdgeS005G000082P05LogH2_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 2 4 = q11EdgeS005G000082P05LogH2 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH2 = N3.frac (45523557869006588740040456380006842490555095262558364948482863477208441855072) (226120114843116814380389154895629610401461908000182423033506675079343525025985) := by simp only [q11EdgeS005G000082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH3 = N3.frac (1616271879808786642924269503188821099702016662858719) (11232865020389883336068009778215608172875332867056133) := by simp only [q11EdgeS005G000082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11232865020389883336068009778215608172875332867056133 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45224022968623362876077830979125922080292381600036484606701335015868705005197 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (1616271879808786642924269503188821099702016662858719 : Int) * (45224022968623362876077830979125922080292381600036484606701335015868705005197 : Int) = (59906980076645172792525080176184082052542732504376068356305692267947369975 : Int) * 4026045259738523495500009 * 11232865020389883336068009778215608172875332867056133 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH3) = N3.frac (59906980076645172792525080176184082052542732504376068356305692267947369975) (45224022968623362876077830979125922080292381600036484606701335015868705005197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45224022968623362876077830979125922080292381600036484606701335015868705005197 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (226120114843116814380389154895629610401461908000182423033506675079343525025985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45224022968623362876077830979125922080292381600036484606701335015868705005197 + (59906980076645172792525080176184082052542732504376068356305692267947369975 : Int) * 5) * (226120114843116814380389154895629610401461908000182423033506675079343525025985 : Int) = (45523557869006588740040456380006842490555095262558364948482863477208441855072 : Int) * 5 * 45224022968623362876077830979125922080292381600036484606701335015868705005197 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH3)) = N3.frac (45523557869006588740040456380006842490555095262558364948482863477208441855072) (226120114843116814380389154895629610401461908000182423033506675079343525025985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226120114843116814380389154895629610401461908000182423033506675079343525025985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (226120114843116814380389154895629610401461908000182423033506675079343525025985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45523557869006588740040456380006842490555095262558364948482863477208441855072 : Int) * 226120114843116814380389154895629610401461908000182423033506675079343525025985 = (45523557869006588740040456380006842490555095262558364948482863477208441855072 : Int) * 226120114843116814380389154895629610401461908000182423033506675079343525025985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH3)) = q11EdgeS005G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 2 3 q11EdgeS005G000082P05LogH3 q11EdgeS005G000082P05LogH2 q11EdgeS005G000082P05LogH3_exact hBridge32
theorem q11EdgeS005G000082P05LogH1_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 1 5 = q11EdgeS005G000082P05LogH1 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH1 = N3.frac (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151) (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773) := by simp only [q11EdgeS005G000082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH2 = N3.frac (45523557869006588740040456380006842490555095262558364948482863477208441855072) (226120114843116814380389154895629610401461908000182423033506675079343525025985) := by simp only [q11EdgeS005G000082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (226120114843116814380389154895629610401461908000182423033506675079343525025985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (45523557869006588740040456380006842490555095262558364948482863477208441855072 : Int) * (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) = (337465361904238625280145643641771315034760150555909582966083854116760173456149573252812039611630560 : Int) * 4026045259738523495500009 * 226120114843116814380389154895629610401461908000182423033506675079343525025985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH2) = N3.frac (337465361904238625280145643641771315034760150555909582966083854116760173456149573252812039611630560) (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 + (337465361904238625280145643641771315034760150555909582966083854116760173456149573252812039611630560 : Int) * 3) * (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) = (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151 : Int) * 3 * 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH2)) = N3.frac (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151) (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151 : Int) * 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 = (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151 : Int) * 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH2)) = q11EdgeS005G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 1 4 q11EdgeS005G000082P05LogH2 q11EdgeS005G000082P05LogH1 q11EdgeS005G000082P05LogH2_exact hBridge32
theorem q11EdgeS005G000082P05LogH0_exact : hsum (q11EdgeS005G000082P05LogY ^ 2) 0 6 = q11EdgeS005G000082P05LogH0 := by
  have hBridge1 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge8 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P05LogH0 = N3.frac (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732) (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957) := by simp only [q11EdgeS005G000082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P05LogH1 = N3.frac (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151) (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773) := by simp only [q11EdgeS005G000082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37064915145175005858025 : Int) * (61028786461614971754356870883283737058498996312063475093770730400888861020602921744097671014431146151 : Int) * (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) = (2262026791612764122875748635195690276752740409407751750672627019510666030310783898529631172264664244927193051784439931211775 : Int) * 4026045259738523495500009 * 182073963299132199387230175718925897230392708484522696532413939640316302541440316512534576924458546773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH1) = N3.frac (2262026791612764122875748635195690276752740409407751750672627019510666030310783898529631172264664244927193051784439931211775) (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 + (2262026791612764122875748635195690276752740409407751750672627019510666030310783898529631172264664244927193051784439931211775 : Int) * 1) * (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) = (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732 : Int) * 1 * 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH1)) = N3.frac (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732) (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732 : Int) * 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 = (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732 : Int) * 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P05LogY ^ 2) * q11EdgeS005G000082P05LogH1)) = q11EdgeS005G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 0 5 q11EdgeS005G000082P05LogH1 q11EdgeS005G000082P05LogH0 q11EdgeS005G000082P05LogH1_exact hBridge32
theorem q11EdgeS005G000082P05LogP0_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P05LogP0 := by
  have hBridge1 : q11EdgeS005G000082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P05LogP1_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P05LogP1 := by
  have hBridge1 : q11EdgeS005G000082P05LogP1 = N3.frac (37064915145175005858025) (4026045259738523495500009) := by simp only [q11EdgeS005G000082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (37064915145175005858025 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 1 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP0 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37064915145175005858025 : Int) * 4026045259738523495500009 = (37064915145175005858025 : Int) * 4026045259738523495500009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP0 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 0 q11EdgeS005G000082P05LogP0 q11EdgeS005G000082P05LogP1 q11EdgeS005G000082P05LogP0_exact hBridge19
theorem q11EdgeS005G000082P05LogP2_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P05LogP2 := by
  have hBridge1 : q11EdgeS005G000082P05LogP2 = N3.frac (1373807934719023525580179711627593066456900625) (16209040433463035116981255091220213813672919000081) := by simp only [q11EdgeS005G000082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP1 = N3.frac (37064915145175005858025) (4026045259738523495500009) := by simp only [q11EdgeS005G000082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16209040433463035116981255091220213813672919000081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37064915145175005858025 : Int) * (37064915145175005858025 : Int) * (16209040433463035116981255091220213813672919000081 : Int) = (1373807934719023525580179711627593066456900625 : Int) * 4026045259738523495500009 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP1 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (1373807934719023525580179711627593066456900625) (16209040433463035116981255091220213813672919000081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16209040433463035116981255091220213813672919000081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16209040433463035116981255091220213813672919000081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1373807934719023525580179711627593066456900625 : Int) * 16209040433463035116981255091220213813672919000081 = (1373807934719023525580179711627593066456900625 : Int) * 16209040433463035116981255091220213813672919000081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP1 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 1 q11EdgeS005G000082P05LogP1 q11EdgeS005G000082P05LogP2 q11EdgeS005G000082P05LogP1_exact hBridge19
theorem q11EdgeS005G000082P05LogP3_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P05LogP3 := by
  have hBridge1 : q11EdgeS005G000082P05LogP3 = N3.frac (50920074526128730829265153804711626735182451459183296365560283765625) (65258330402053914684094994197872903434765341414194061481531507959406500729) := by simp only [q11EdgeS005G000082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP2 = N3.frac (1373807934719023525580179711627593066456900625) (16209040433463035116981255091220213813672919000081) := by simp only [q11EdgeS005G000082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (16209040433463035116981255091220213813672919000081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65258330402053914684094994197872903434765341414194061481531507959406500729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1373807934719023525580179711627593066456900625 : Int) * (37064915145175005858025 : Int) * (65258330402053914684094994197872903434765341414194061481531507959406500729 : Int) = (50920074526128730829265153804711626735182451459183296365560283765625 : Int) * 16209040433463035116981255091220213813672919000081 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP2 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (50920074526128730829265153804711626735182451459183296365560283765625) (65258330402053914684094994197872903434765341414194061481531507959406500729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65258330402053914684094994197872903434765341414194061481531507959406500729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (65258330402053914684094994197872903434765341414194061481531507959406500729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50920074526128730829265153804711626735182451459183296365560283765625 : Int) * 65258330402053914684094994197872903434765341414194061481531507959406500729 = (50920074526128730829265153804711626735182451459183296365560283765625 : Int) * 65258330402053914684094994197872903434765341414194061481531507959406500729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP2 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 2 q11EdgeS005G000082P05LogP2 q11EdgeS005G000082P05LogP3 q11EdgeS005G000082P05LogP2_exact hBridge19
theorem q11EdgeS005G000082P05LogP4_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P05LogP4 := by
  have hBridge1 : q11EdgeS005G000082P05LogP4 = N3.frac (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625) (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561) := by simp only [q11EdgeS005G000082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP3 = N3.frac (50920074526128730829265153804711626735182451459183296365560283765625) (65258330402053914684094994197872903434765341414194061481531507959406500729) := by simp only [q11EdgeS005G000082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (65258330402053914684094994197872903434765341414194061481531507959406500729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50920074526128730829265153804711626735182451459183296365560283765625 : Int) * (37064915145175005858025 : Int) * (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 : Int) = (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625 : Int) * 65258330402053914684094994197872903434765341414194061481531507959406500729 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP3 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625) (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625 : Int) * 262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 = (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625 : Int) * 262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP3 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 3 q11EdgeS005G000082P05LogP3 q11EdgeS005G000082P05LogP4 q11EdgeS005G000082P05LogP3_exact hBridge19
theorem q11EdgeS005G000082P05LogP5_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P05LogP5 := by
  have hBridge1 : q11EdgeS005G000082P05LogP5 = N3.frac (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625) (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049) := by simp only [q11EdgeS005G000082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP4 = N3.frac (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625) (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561) := by simp only [q11EdgeS005G000082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1887348241496948804866400512297390164156278100952194445163416104201214434410890681125390625 : Int) * (37064915145175005858025 : Int) * (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 : Int) = (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625 : Int) * 262732991773639537355310498872908942612399290742456993553266868167844592411890788618376012878006561 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP4 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625) (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625 : Int) * 1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 = (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625 : Int) * 1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP4 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 4 q11EdgeS005G000082P05LogP4 q11EdgeS005G000082P05LogP5 q11EdgeS005G000082P05LogP4_exact hBridge19
theorem q11EdgeS005G000082P05LogP6_exact : (q11EdgeS005G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P05LogP6 := by
  have hBridge1 : q11EdgeS005G000082P05LogP6 = N3.frac (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625) (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441) := by simp only [q11EdgeS005G000082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P05LogP5 = N3.frac (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625) (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049) := by simp only [q11EdgeS005G000082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge10 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge9.trans hBridge8
  have hInt11 : (1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69954402420479672227177446485902438156557972660461195860770029918926953464044667499124949629658341283941416015625 : Int) * (37064915145175005858025 : Int) * (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 : Int) = (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625 : Int) * 1057774916107181948012144612941772589814658959454439450927847279279925032565276533233399778502847635866060284885769877559049 * 4026045259738523495500009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P05LogP5 * (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625) (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625 : Int) * 4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 = (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625 : Int) * 4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P05LogP5 * (q11EdgeS005G000082P05LogY ^ 2)) = q11EdgeS005G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05LogY ^ 2) 5 q11EdgeS005G000082P05LogP5 q11EdgeS005G000082P05LogP6 q11EdgeS005G000082P05LogP5_exact hBridge19
def q11EdgeS005G000082P05LogPositive : QI := ⟨((137619342651 : Rat) / 274877906944), ((275238685303 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P05LogPositive_exact : logPos q11EdgeS005G000082P05LogArgument q11EdgeS005G000082P05LogK = q11EdgeS005G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P05LogArgument q11EdgeS005G000082P05LogK q11EdgeS005G000082P05LogDown q11EdgeS005G000082P05LogUp q11EdgeS005G000082P05LogY q11EdgeS005G000082P05LogH0 q11EdgeS005G000082P05LogP6 q11EdgeS005G000082P05LogPositive
    q11EdgeS005G000082P05LogDown_exact q11EdgeS005G000082P05LogUp_exact q11EdgeS005G000082P05LogY_exact q11EdgeS005G000082P05LogH0_exact q11EdgeS005G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05LogDown = N3.frac (906989122221) (1099511627776) := by simp only [q11EdgeS005G000082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P05LogUp = N3.frac (453494561111) (549755813888) := by simp only [q11EdgeS005G000082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P05LogY = N3.frac (-192522505555) (2006500749997) := by simp only [q11EdgeS005G000082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P05LogH0 = N3.frac (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732) (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957) := by simp only [q11EdgeS005G000082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P05LogP6 = N3.frac (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625) (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441) := by simp only [q11EdgeS005G000082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (906989122221 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2006500749997 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-192522505555 : Int) * 1 < (0 : Int) * 2006500749997 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082P05LogY) = N3.frac (192522505555) (2006500749997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-192522505555) (2006500749997))
  have hInt18 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-192522505555 : Int) * (735300043653889854095291965403844095018311399311334291243670791560498713598047421429275677674738075900106970477622965079632732 : Int) * (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) = (-141561806738947751932418986908808442601516804200636179260421597826797360707250438729271152694761150700648355848872388297739163663829826260 : Int) * 2006500749997 * 733038016862277089972416216768648404741558658901926539492998164540988047567736637530746046502473411655179777425838525148420957 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0) = N3.frac (-141561806738947751932418986908808442601516804200636179260421597826797360707250438729271152694761150700648355848872388297739163663829826260) (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-141561806738947751932418986908808442601516804200636179260421597826797360707250438729271152694761150700648355848872388297739163663829826260 : Int) * (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) = (-283123613477895503864837973817616885203033608401272358520843195653594721414500877458542305389522301401296711697744776595478327327659652520 : Int) * 1 * 1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) = N3.frac (-283123613477895503864837973817616885203033608401272358520843195653594721414500877458542305389522301401296711697744776595478327327659652520) (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8544983790666371313545774355520714603649906779090706517249378312410298812563288510712783887384790282909888424247360193316114669413635276908236452803321048155677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (192522505555 : Int) * (2592853989746504091515967398727940260767625359189252048430764896877970397121346142023080002798295787777362199774279066804272929931640625 : Int) * (8544983790666371313545774355520714603649906779090706517249378312410298812563288510712783887384790282909888424247360193316114669413635276908236452803321048155677 : Int) = (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 2006500749997 * 4258649686863634246140384078231286858918243932710945285740616418043960692173885503301857995265985251635558262314263709147907101724770847064677531441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) = N3.frac (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875) (8544983790666371313545774355520714603649906779090706517249378312410298812563288510712783887384790282909888424247360193316114669413635276908236452803321048155677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2006500749997 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-192522505555 : Int) * (-192522505555 : Int) * (4026045259738523495500009 : Int) = (37064915145175005858025 : Int) * 2006500749997 * 2006500749997 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) = N3.frac (37064915145175005858025) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082P05LogY ^ 2) = (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogY) := pow_two q11EdgeS005G000082P05LogY
  have hBridge39 : (q11EdgeS005G000082P05LogY ^ 2) = N3.frac (37064915145175005858025) (4026045259738523495500009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4026045259738523495500009 - (37064915145175005858025 : Int) * 1) * (4026045259738523495500009 : Int) = (3988980344593348489641984 : Int) * 1 * 4026045259738523495500009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2)) = N3.frac (3988980344593348489641984) (4026045259738523495500009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8544983790666371313545774355520714603649906779090706517249378312410298812563288510712783887384790282909888424247360193316114669413635276908236452803321048155677 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4026045259738523495500009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8466316245051517835021616610782597892602384587497890148849684215877301156021883425183881661503756491936536048990405333350681221505737229295388028175533423460352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3988980344593348489641984 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 4026045259738523495500009 * (8466316245051517835021616610782597892602384587497890148849684215877301156021883425183881661503756491936536048990405333350681221505737229295388028175533423460352 : Int) = (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 8544983790666371313545774355520714603649906779090706517249378312410298812563288510712783887384790282909888424247360193316114669413635276908236452803321048155677 * (3988980344593348489641984 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))) = N3.frac (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875) (8466316245051517835021616610782597892602384587497890148849684215877301156021883425183881661503756491936536048990405333350681221505737229295388028175533423460352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8466316245051517835021616610782597892602384587497890148849684215877301156021883425183881661503756491936536048990405333350681221505737229295388028175533423460352 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * (4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 : Int) = (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 1 * 8466316245051517835021616610782597892602384587497890148849684215877301156021883425183881661503756491936536048990405333350681221505737229295388028175533423460352 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2)))) = N3.frac (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875) (4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((453494561111 : Int) * 1099511627776 - (906989122221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (906989122221 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (906989122221 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (906989122221 : Int) = (1 : Int) * 1099511627776 * (906989122221 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) / q11EdgeS005G000082P05LogDown) = N3.frac (1) (906989122221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-283123613477895503864837973817616885203033608401272358520843195653594721414500877458542305389522301401296711697744776595478327327659652520 : Int) * 4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 - (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129) * (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) = (-26889869744149082836398900899730760082115657485497699255660158293663427647971216768793473668101128116813226696382015677958331426377298780570692420609783278990915 : Int) * 1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 * 4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) = N3.frac (-26889869744149082836398900899730760082115657485497699255660158293663427647971216768793473668101128116813226696382015677958331426377298780570692420609783278990915) (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-26889869744149082836398900899730760082115657485497699255660158293663427647971216768793473668101128116813226696382015677958331426377298780570692420609783278990915 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808) * (66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000 : Int) = (33349410835802669646130606672267317020648002471337148575986485489724379594638326000366213351504331543182521892001103021280853118770789305481297727705681549848789797798261376993 : Int) * 139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogK : Rat) * L2.lo)) = N3.frac (33349410835802669646130606672267317020648002471337148575986485489724379594638326000366213351504331543182521892001103021280853118770789305481297727705681549848789797798261376993) (66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-283123613477895503864837973817616885203033608401272358520843195653594721414500877458542305389522301401296711697744776595478327327659652520 : Int) * 4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 + (499182746644275247000713061892798778787343301778671647790307063892088057936919918636716238776944316346900315209290661384945851250500407996826171875 : Int) * 1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129) * (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) = (-26889869744116136775120378733428713020030732766097734597742765964909267381754338956969636953471104845053948371503120257154518242725892354388159393681992751647165 : Int) * 1470841330610472513686883786988538351949935060041485101960899657281636928692076274865216880454155539201669544554812530756922995960772487129 * 4233158122525758917510808305391298946301192293748945074424842107938650578010941712591940830751878245968268024495202666675340610752868614647694014087766711730176 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) = N3.frac (-26889869744116136775120378733428713020030732766097734597742765964909267381754338956969636953471104845053948371503120257154518242725892354388159393681992751647165) (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (906989122221 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-26889869744116136775120378733428713020030732766097734597742765964909267381754338956969636953471104845053948371503120257154518242725892354388159393681992751647165 : Int) * 906989122221 + (1 : Int) * 139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808) * (19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544 : Int) = (-3841409963423159578138016847505919927598775278797533820337079415687099665261733685679471156296549603616803218309274122988464422662242221121166775555038382223131 : Int) * 139694218043350044277856674077912865227939345693715187456019789561975469074361076515534047414811982116952844808341688000286240154844664283373902464896301487095808 * 906989122221 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) / q11EdgeS005G000082P05LogDown)) = N3.frac (-3841409963423159578138016847505919927598775278797533820337079415687099665261733685679471156296549603616803218309274122988464422662242221121166775555038382223131) (19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3841409963423159578138016847505919927598775278797533820337079415687099665261733685679471156296549603616803218309274122988464422662242221121166775555038382223131 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544) * (9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000 : Int) = (4764201547984545983130221450614344668912076056804828588550823194455685431224963011531772348242736126522299246548639433890834330987000005878143700472476464771601889780393038121 : Int) * 19956316863335720611122382011130409318277049384816455350859969937425067010623010930790578202115997445278977829763098285755177164977809183339128923556614498156544 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) / q11EdgeS005G000082P05LogDown)) + ((q11EdgeS005G000082P05LogK : Rat) * L2.hi)) = N3.frac (4764201547984545983130221450614344668912076056804828588550823194455685431224963011531772348242736126522299246548639433890834330987000005878143700472476464771601889780393038121) (9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (550477370604 : Int) * 66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000 ≤ (33349410835802669646130606672267317020648002471337148575986485489724379594638326000366213351504331543182521892001103021280853118770789305481297727705681549848789797798261376993 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (33349410835802669646130606672267317020648002471337148575986485489724379594638326000366213351504331543182521892001103021280853118770789305481297727705681549848789797798261376993 : Int) * 1099511627776 < ((550477370604 : Int)+1) * 66611393949198743952682816542583878149003670546395868042001623898494467293911493547217391688734046038128302005930751800673599316999752179800940735290671104000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogK : Rat) * L2.lo))) = N3.frac (550477370604) 1099511627776 := root129_rdn_cert (550477370604 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((550477370606 : Int)-1) * 9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000 < (4764201547984545983130221450614344668912076056804828588550823194455685431224963011531772348242736126522299246548639433890834330987000005878143700472476464771601889780393038121 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4764201547984545983130221450614344668912076056804828588550823194455685431224963011531772348242736126522299246548639433890834330987000005878143700472476464771601889780393038121 : Int) * 1099511627776 ≤ (550477370606 : Int) * 9515913421314106278954688077511982592714810078056552577428803414070638184844499078173913098390578005446900286561535971524799902428536025685848676470095872000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) / q11EdgeS005G000082P05LogDown)) + ((q11EdgeS005G000082P05LogK : Rat) * L2.hi))) = N3.frac (550477370606) 1099511627776 := root129_rup_cert (550477370606 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082P05LogPositive.lo = N3.frac (137619342651) (274877906944) := by simp only [q11EdgeS005G000082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082P05LogPositive.hi = N3.frac (275238685303) (549755813888) := by simp only [q11EdgeS005G000082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (550477370604 : Int) * 274877906944 = (137619342651 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogK : Rat) * L2.lo))) = q11EdgeS005G000082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (550477370606 : Int) * 549755813888 = (275238685303 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082P05LogY * q11EdgeS005G000082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P05LogY) * q11EdgeS005G000082P05LogP6) / ((1 : Rat) - (q11EdgeS005G000082P05LogY ^ 2))))) + ((q11EdgeS005G000082P05LogUp - q11EdgeS005G000082P05LogDown) / q11EdgeS005G000082P05LogDown)) + ((q11EdgeS005G000082P05LogK : Rat) * L2.hi))) = q11EdgeS005G000082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082P05LogValue : QI := ⟨((137619342651 : Rat) / 274877906944), ((275238685303 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P05LogValue_exact : logI q11EdgeS005G000082P05LogArgument = q11EdgeS005G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P05LogArgument q11EdgeS005G000082P05LogK q11EdgeS005G000082P05LogPositive q11EdgeS005G000082P05LogValue q11EdgeS005G000082P05LogK_exact q11EdgeS005G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05LogArgument = N3.frac (87120731645932834845201802251403457653849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (52806728944235102826185559190684506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 52806728944235102826185559190684506250000 < (87120731645932834845201802251403457653849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P05LogPositive.lo = N3.frac (137619342651) (274877906944) := by simp only [q11EdgeS005G000082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P05LogPositive.hi = N3.frac (275238685303) (549755813888) := by simp only [q11EdgeS005G000082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P05LogValue.lo = N3.frac (137619342651) (274877906944) := by simp only [q11EdgeS005G000082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P05LogValue.hi = N3.frac (275238685303) (549755813888) := by simp only [q11EdgeS005G000082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137619342651 : Int) * 274877906944 = (137619342651 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P05LogPositive.lo = q11EdgeS005G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (275238685303 : Int) * 549755813888 = (275238685303 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P05LogPositive.hi = q11EdgeS005G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P05AtanMagnitude : Rat := ((163880714505467088293 : Rat) / 245486950893750000000)
def q11EdgeS005G000082P05AtanReduced : Rat := ((163880714505467088293 : Rat) / 245486950893750000000)
def q11EdgeS005G000082P05AtanRatio : Rat := ((-80937994659381646828 : Rat) / 1473589947091401264879)
def q11EdgeS005G000082P05AtanDown : Rat := ((-60391472155 : Rat) / 1099511627776)
def q11EdgeS005G000082P05AtanUp : Rat := ((-30195736077 : Rat) / 549755813888)
def q11EdgeS005G000082P05AtanIndex : Nat := 3
theorem q11EdgeS005G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P05AtanArgument = q11EdgeS005G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P05AtanArgument = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 245486950893750000000 ≤ (163880714505467088293 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P05AtanMagnitude = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (163880714505467088293 : Int) * 245486950893750000000 = (163880714505467088293 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P05AtanArgument = q11EdgeS005G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P05AtanMagnitude = q11EdgeS005G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P05AtanMagnitude = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (163880714505467088293 : Int) * 1 ≤ (1 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P05AtanReduced = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (163880714505467088293 : Int) * 245486950893750000000 = (163880714505467088293 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P05AtanMagnitude = q11EdgeS005G000082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P05AtanIndex_exact : atIdx q11EdgeS005G000082P05AtanReduced = q11EdgeS005G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P05AtanReduced = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 245486950893750000000 ≤ (163880714505467088293 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 245486950893750000000 ≤ (163880714505467088293 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 245486950893750000000 ≤ (163880714505467088293 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P05AtanIndex]
theorem q11EdgeS005G000082P05AtanRatio_exact : (q11EdgeS005G000082P05AtanReduced - (q11EdgeS005G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P05AtanReduced * ((q11EdgeS005G000082P05AtanIndex : Rat) / 4)) = q11EdgeS005G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P05AtanReduced = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((163880714505467088293 : Int) * 4 - (3 : Int) * 245486950893750000000) * (245486950893750000000 : Int) = (-20234498664845411707 : Int) * 245486950893750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P05AtanReduced - ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20234498664845411707) (245486950893750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (163880714505467088293 : Int) * (3 : Int) * (327315934525000000000 : Int) = (163880714505467088293 : Int) * 245486950893750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P05AtanReduced * ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (163880714505467088293) (327315934525000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 327315934525000000000 + (163880714505467088293 : Int) * 1) * (327315934525000000000 : Int) = (491196649030467088293 : Int) * 1 * 327315934525000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P05AtanReduced * ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (491196649030467088293) (327315934525000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (327315934525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1473589947091401264879 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (491196649030467088293 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-20234498664845411707 : Int) * 327315934525000000000 * (1473589947091401264879 : Int) = (-80937994659381646828 : Int) * 245486950893750000000 * (491196649030467088293 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P05AtanReduced - ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P05AtanReduced * ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-80937994659381646828) (1473589947091401264879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P05AtanRatio = N3.frac (-80937994659381646828) (1473589947091401264879) := by simp only [q11EdgeS005G000082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1473589947091401264879 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1473589947091401264879 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-80937994659381646828 : Int) * 1473589947091401264879 = (-80937994659381646828 : Int) * 1473589947091401264879 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P05AtanReduced - ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P05AtanReduced * ((q11EdgeS005G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P05AtanDown_exact : rdn q11EdgeS005G000082P05AtanRatio = q11EdgeS005G000082P05AtanDown := by
  have hBridge1 : q11EdgeS005G000082P05AtanRatio = N3.frac (-80937994659381646828) (1473589947091401264879) := by simp only [q11EdgeS005G000082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1473589947091401264879 : Nat) := by decide +kernel
  have hInt3 : (-60391472155 : Int) * 1473589947091401264879 ≤ (-80937994659381646828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-80937994659381646828 : Int) * 1099511627776 < ((-60391472155 : Int)+1) * 1473589947091401264879 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P05AtanRatio) = N3.frac (-60391472155) 1099511627776 := root129_rdn_cert (-60391472155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60391472155 : Int) * 1099511627776 = (-60391472155 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P05AtanRatio) = q11EdgeS005G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P05AtanUp_exact : rup q11EdgeS005G000082P05AtanRatio = q11EdgeS005G000082P05AtanUp := by
  have hBridge1 : q11EdgeS005G000082P05AtanRatio = N3.frac (-80937994659381646828) (1473589947091401264879) := by simp only [q11EdgeS005G000082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1473589947091401264879 : Nat) := by decide +kernel
  have hInt3 : ((-60391472154 : Int)-1) * 1473589947091401264879 < (-80937994659381646828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-80937994659381646828 : Int) * 1099511627776 ≤ (-60391472154 : Int) * 1473589947091401264879 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P05AtanRatio) = N3.frac (-60391472154) 1099511627776 := root129_rup_cert (-60391472154 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P05AtanUp = N3.frac (-30195736077) (549755813888) := by simp only [q11EdgeS005G000082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60391472154 : Int) * 549755813888 = (-30195736077 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P05AtanRatio) = q11EdgeS005G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P05AtanH0 : Rat := ((255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS005G000082P05AtanH1 : Rat := ((70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313 : Rat) / (99 * 2 ^ 320))
def q11EdgeS005G000082P05AtanH2 : Rat := ((174541814271996950967313089830498953385267498262283294228411301280805510699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G000082P05AtanH3 : Rat := ((144349998661204164803757524271822111967342794117199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G000082P05AtanH4 : Rat := ((13265359846579487658671711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P05AtanP1 : Rat := ((3647129909048140344025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082P05AtanP2 : Rat := ((13301556573473496458048571380172845353200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082P05AtanP3 : Rat := ((48512504816011086460469522764059871083690958154259325722345015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082P05AtanP4 : Rat := ((176931407277315984176920585686180128484902946696932654876465459062348048806931500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082P05AtanP5 : Rat := ((645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082P05AtanP6 : Rat := ((2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082P05AtanH6_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 6 0 = q11EdgeS005G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P05AtanH5_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 5 1 = q11EdgeS005G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3647129909048140344025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH6)) = q11EdgeS005G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 5 0 q11EdgeS005G000082P05AtanH6 q11EdgeS005G000082P05AtanH5 q11EdgeS005G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c889ff511ac505b : q11EdgeS005G000082P05AtanH4 = N3.frac (13265359846579487658671711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanH4_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 4 2 = q11EdgeS005G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH4 = N3.frac (13265359846579487658671711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c889ff511ac505b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3647129909048140344025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3647129909048140344025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH5) = N3.frac (-3647129909048140344025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3647129909048140344025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265359846579487658671711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH5)) = N3.frac (13265359846579487658671711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265359846579487658671711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265359846579487658671711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH5)) = q11EdgeS005G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 4 1 q11EdgeS005G000082P05AtanH5 q11EdgeS005G000082P05AtanH4 q11EdgeS005G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09084012b10f53b4 : q11EdgeS005G000082P05AtanH3 = N3.frac (144349998661204164803757524271822111967342794117199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanH3_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 3 3 = q11EdgeS005G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH3 = N3.frac (144349998661204164803757524271822111967342794117199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09084012b10f53b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH4 = N3.frac (13265359846579487658671711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c889ff511ac505b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3647129909048140344025 : Int) * (13265359846579487658671711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-48380490650746299772467738155700996942075376775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH4) = N3.frac (-48380490650746299772467738155700996942075376775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-48380490650746299772467738155700996942075376775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144349998661204164803757524271822111967342794117199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH4)) = N3.frac (144349998661204164803757524271822111967342794117199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144349998661204164803757524271822111967342794117199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144349998661204164803757524271822111967342794117199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH4)) = q11EdgeS005G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 3 2 q11EdgeS005G000082P05AtanH4 q11EdgeS005G000082P05AtanH3 q11EdgeS005G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3e56bb4489a0dde : q11EdgeS005G000082P05AtanH2 = N3.frac (174541814271996950967313089830498953385267498262283294228411301280805510699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanH2_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 2 4 = q11EdgeS005G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH2 = N3.frac (174541814271996950967313089830498953385267498262283294228411301280805510699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3e56bb4489a0dde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH3 = N3.frac (144349998661204164803757524271822111967342794117199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09084012b10f53b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3647129909048140344025 : Int) * (144349998661204164803757524271822111967342794117199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-75209028212619532286672548609995936330681505680596525125542529432769425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH3) = N3.frac (-75209028212619532286672548609995936330681505680596525125542529432769425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-75209028212619532286672548609995936330681505680596525125542529432769425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174541814271996950967313089830498953385267498262283294228411301280805510699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH3)) = N3.frac (174541814271996950967313089830498953385267498262283294228411301280805510699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174541814271996950967313089830498953385267498262283294228411301280805510699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174541814271996950967313089830498953385267498262283294228411301280805510699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH3)) = q11EdgeS005G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 2 3 q11EdgeS005G000082P05AtanH3 q11EdgeS005G000082P05AtanH2 q11EdgeS005G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7a8e616e67bbe62 : q11EdgeS005G000082P05AtanH1 = N3.frac (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanH1_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 1 5 = q11EdgeS005G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH1 = N3.frac (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7a8e616e67bbe62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH2 = N3.frac (174541814271996950967313089830498953385267498262283294228411301280805510699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3e56bb4489a0dde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3647129909048140344025 : Int) * (174541814271996950967313089830498953385267498262283294228411301280805510699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-127315334242185128803099127886266796391786368286269628948896668384200360531039659361033135644695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH2) = N3.frac (-127315334242185128803099127886266796391786368286269628948896668384200360531039659361033135644695) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-127315334242185128803099127886266796391786368286269628948896668384200360531039659361033135644695 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH2)) = N3.frac (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH2)) = q11EdgeS005G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 1 4 q11EdgeS005G000082P05AtanH2 q11EdgeS005G000082P05AtanH1 q11EdgeS005G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77832106b3f033fa : q11EdgeS005G000082P05AtanH0 = N3.frac (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanH0_exact : hsum (-q11EdgeS005G000082P05AtanDown ^ 2) 0 6 = q11EdgeS005G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge8 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (-3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P05AtanH0 = N3.frac (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77832106b3f033fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P05AtanH1 = N3.frac (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7a8e616e67bbe62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3647129909048140344025 : Int) * (70360256851147847590232617175708952985497462869483271779303476389749050590230098491396715733262313 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-256612997170130642897812574968007296133097392944903802579774944306167346640263279678819547380437319282973894883387229825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH1) = N3.frac (-256612997170130642897812574968007296133097392944903802579774944306167346640263279678819547380437319282973894883387229825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-256612997170130642897812574968007296133097392944903802579774944306167346640263279678819547380437319282973894883387229825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH1)) = N3.frac (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P05AtanDown ^ 2)) * q11EdgeS005G000082P05AtanH1)) = q11EdgeS005G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P05AtanDown ^ 2) 0 5 q11EdgeS005G000082P05AtanH1 q11EdgeS005G000082P05AtanH0 q11EdgeS005G000082P05AtanH1_exact hBridge33
theorem q11EdgeS005G000082P05AtanP0_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cca157c8a6731495 : q11EdgeS005G000082P05AtanP1 = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP1_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP1 = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cca157c8a6731495
  have hBridge2 : q11EdgeS005G000082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP0 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3647129909048140344025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3647129909048140344025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP0 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 0 q11EdgeS005G000082P05AtanP0 q11EdgeS005G000082P05AtanP1 q11EdgeS005G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03c3b2169bb9b9d1 : q11EdgeS005G000082P05AtanP2 = N3.frac (13301556573473496458048571380172845353200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP2_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP2 = N3.frac (13301556573473496458048571380172845353200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03c3b2169bb9b9d1
  have hBridge2 : q11EdgeS005G000082P05AtanP1 = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cca157c8a6731495
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3647129909048140344025 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13301556573473496458048571380172845353200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP1 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (13301556573473496458048571380172845353200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13301556573473496458048571380172845353200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13301556573473496458048571380172845353200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP1 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 1 q11EdgeS005G000082P05AtanP1 q11EdgeS005G000082P05AtanP2 q11EdgeS005G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d858d9651730ae8d : q11EdgeS005G000082P05AtanP3 = N3.frac (48512504816011086460469522764059871083690958154259325722345015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP3_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP3 = N3.frac (48512504816011086460469522764059871083690958154259325722345015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d858d9651730ae8d
  have hBridge2 : q11EdgeS005G000082P05AtanP2 = N3.frac (13301556573473496458048571380172845353200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03c3b2169bb9b9d1
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13301556573473496458048571380172845353200625 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48512504816011086460469522764059871083690958154259325722345015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP2 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (48512504816011086460469522764059871083690958154259325722345015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48512504816011086460469522764059871083690958154259325722345015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48512504816011086460469522764059871083690958154259325722345015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP2 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 2 q11EdgeS005G000082P05AtanP2 q11EdgeS005G000082P05AtanP3 q11EdgeS005G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_073a61cffb79899a : q11EdgeS005G000082P05AtanP4 = N3.frac (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP4_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP4 = N3.frac (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_073a61cffb79899a
  have hBridge2 : q11EdgeS005G000082P05AtanP3 = N3.frac (48512504816011086460469522764059871083690958154259325722345015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d858d9651730ae8d
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48512504816011086460469522764059871083690958154259325722345015625 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP3 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP3 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 3 q11EdgeS005G000082P05AtanP3 q11EdgeS005G000082P05AtanP4 q11EdgeS005G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f2cbb0107683402 : q11EdgeS005G000082P05AtanP5 = N3.frac (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP5_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP5 = N3.frac (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f2cbb0107683402
  have hBridge2 : q11EdgeS005G000082P05AtanP4 = N3.frac (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_073a61cffb79899a
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176931407277315984176920585686180128484902946696932654876465459062348048806931500390625 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP4 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP4 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 4 q11EdgeS005G000082P05AtanP4 q11EdgeS005G000082P05AtanP5 q11EdgeS005G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_471e0d873159fae1 : q11EdgeS005G000082P05AtanP6 = N3.frac (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanP6_exact : (q11EdgeS005G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P05AtanP6 = N3.frac (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_471e0d873159fae1
  have hBridge2 : q11EdgeS005G000082P05AtanP5 = N3.frac (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f2cbb0107683402
  have hBridge3 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60391472155 : Int) * (-60391472155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3647129909048140344025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P05AtanDown ^ 2) = (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanDown) := pow_two q11EdgeS005G000082P05AtanDown
  have hBridge10 : (q11EdgeS005G000082P05AtanDown ^ 2) = N3.frac (3647129909048140344025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645291827331076921950575195630773248018789593933997774031458451369714305646842630582746793936539109384765625 : Int) * (3647129909048140344025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P05AtanP5 * (q11EdgeS005G000082P05AtanDown ^ 2)) = N3.frac (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P05AtanP5 * (q11EdgeS005G000082P05AtanDown ^ 2)) = q11EdgeS005G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P05AtanDown ^ 2) 5 q11EdgeS005G000082P05AtanP5 q11EdgeS005G000082P05AtanP6 q11EdgeS005G000082P05AtanP5_exact hBridge19
def q11EdgeS005G000082P05AtanSeries : QI := ⟨((-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985 : Rat) / (1287 * 2 ^ 520)), ((-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS005G000082P05AtanShifted : QI := ⟨((1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G000082P05AtanPositive : QI := ⟨((1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G000082P05AtanValue : QI := ⟨((323603050065 : Rat) / 549755813888), ((161801525033 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3c58ec69497ed043 : q11EdgeS005G000082P05AtanSeries.lo = N3.frac (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71e5c503d25ca0c7 : q11EdgeS005G000082P05AtanSeries.hi = N3.frac (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanSeries_exact : atser q11EdgeS005G000082P05AtanRatio = q11EdgeS005G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P05AtanRatio q11EdgeS005G000082P05AtanDown q11EdgeS005G000082P05AtanUp q11EdgeS005G000082P05AtanH0 q11EdgeS005G000082P05AtanP6 q11EdgeS005G000082P05AtanSeries
    q11EdgeS005G000082P05AtanDown_exact q11EdgeS005G000082P05AtanUp_exact q11EdgeS005G000082P05AtanH0_exact q11EdgeS005G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05AtanDown = N3.frac (-60391472155) (1099511627776) := by simp only [q11EdgeS005G000082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P05AtanUp = N3.frac (-30195736077) (549755813888) := by simp only [q11EdgeS005G000082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P05AtanH0 = N3.frac (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77832106b3f033fa
  have hBridge7 : q11EdgeS005G000082P05AtanP6 = N3.frac (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_471e0d873159fae1
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-60391472155 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-60391472155 : Int) * (255386124933433819733038185453330168262507776097148223967655501353217947233027014988656070427353207992871440130418614614399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-15423144052690819752943065110356514908646703090641901542650370830605426479969610272050190718085220210851419015130925332979153270559845 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) = N3.frac (-15423144052690819752943065110356514908646703090641901542650370830605426479969610272050190718085220210851419015130925332979153270559845) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082P05AtanDown) = N3.frac (60391472155) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60391472155) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60391472155 : Int) * (2353463123523498857789840356334957997610699623051039434325628330866765681931199128554376935931101050674972076636227848281494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) = N3.frac (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat)) = N3.frac (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-15423144052690819752943065110356514908646703090641901542650370830605426479969610272050190718085220210851419015130925332979153270559845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) - (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat))) = N3.frac (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-15423144052690819752943065110356514908646703090641901542650370830605426479969610272050190718085220210851419015130925332979153270559845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (142129102692088706758389448721497893765801122815555844141883134546419406695257598797851920129657308100328820121579280163727417995350341796875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-242390681844138641342361505475957550702015663038749014999035012688448873660897687513392770102978433074214180750655158629650861049665150861771607129131850444735 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) + (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat))) = N3.frac (-242390681844138641342361505475957550702015663038749014999035012688448873660897687513392770102978433074214180750655158629650861049665150861771607129131850444735) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-30195736077 : Int) * 1099511627776 - (-60391472155 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082P05AtanUp - q11EdgeS005G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-242390681844138641342361505475957550702015663038749014999035012688448873660897687513392770102978433074214180750655158629650861049665150861771607129131850444735 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) + (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P05AtanUp - q11EdgeS005G000082P05AtanDown)) = N3.frac (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082P05AtanSeries.lo = N3.frac (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c58ec69497ed043
  have hBridge53 : q11EdgeS005G000082P05AtanSeries.hi = N3.frac (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71e5c503d25ca0c7
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) - (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat))) = q11EdgeS005G000082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082P05AtanDown * q11EdgeS005G000082P05AtanH0) + (((-q11EdgeS005G000082P05AtanDown) * q11EdgeS005G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P05AtanUp - q11EdgeS005G000082P05AtanDown)) = q11EdgeS005G000082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_83ace905c4820aae : q11EdgeS005G000082P05AtanShifted.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c4f88ac6234e34e : q11EdgeS005G000082P05AtanShifted.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanShifted_exact : atanS q11EdgeS005G000082P05AtanReduced = q11EdgeS005G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P05AtanReduced q11EdgeS005G000082P05AtanRatio q11EdgeS005G000082P05AtanIndex q11EdgeS005G000082P05AtanSeries q11EdgeS005G000082P05AtanShifted
    q11EdgeS005G000082P05AtanIndex_exact q11EdgeS005G000082P05AtanRatio_exact q11EdgeS005G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P05AtanSeries.lo = N3.frac (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c58ec69497ed043
  have hBridge9 : q11EdgeS005G000082P05AtanSeries.hi = N3.frac (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71e5c503d25ca0c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-242390681844138669483923838509521488863126509895331980627657330168506013753758327704435295763982995048894366422802162494757245122362623279800370208499526225985 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P05AtanSeries.lo) = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-242390681840120950958104823474169435067271858003250569189425194817293138653859834085531731749883599119571466583772461369297610725998709317072363105942654988223 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P05AtanSeries.hi) = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P05AtanShifted.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83ace905c4820aae
  have hBridge21 : q11EdgeS005G000082P05AtanShifted.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c4f88ac6234e34e
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P05AtanSeries.lo) = q11EdgeS005G000082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P05AtanSeries.hi) = q11EdgeS005G000082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4f315b96ec128ead : q11EdgeS005G000082P05AtanPositive.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e951e80d07b06436 : q11EdgeS005G000082P05AtanPositive.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P05AtanPositive_exact : atanP q11EdgeS005G000082P05AtanMagnitude = q11EdgeS005G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P05AtanMagnitude q11EdgeS005G000082P05AtanReduced q11EdgeS005G000082P05AtanShifted q11EdgeS005G000082P05AtanPositive
    q11EdgeS005G000082P05AtanReduced_exact q11EdgeS005G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05AtanMagnitude = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (163880714505467088293 : Int) * 1 ≤ (1 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P05AtanShifted.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83ace905c4820aae
  have hBridge10 : q11EdgeS005G000082P05AtanShifted.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c4f88ac6234e34e
  have hBridge11 : q11EdgeS005G000082P05AtanPositive.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f315b96ec128ead
  have hBridge12 : q11EdgeS005G000082P05AtanPositive.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e951e80d07b06436
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P05AtanShifted.lo = q11EdgeS005G000082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P05AtanShifted.hi = q11EdgeS005G000082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P05AtanValue_exact : atanI q11EdgeS005G000082P05AtanArgument = q11EdgeS005G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P05AtanArgument q11EdgeS005G000082P05AtanMagnitude q11EdgeS005G000082P05AtanPositive q11EdgeS005G000082P05AtanValue
    q11EdgeS005G000082P05AtanMagnitude_exact q11EdgeS005G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05AtanArgument = N3.frac (163880714505467088293) (245486950893750000000) := by simp only [q11EdgeS005G000082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 245486950893750000000 ≤ (163880714505467088293 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P05AtanPositive.lo = N3.frac (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f315b96ec128ead
  have hBridge10 : q11EdgeS005G000082P05AtanPositive.hi = N3.frac (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e951e80d07b06436
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (647206100130 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 443654656205896058499743301169918294391364354420552578190221090820387162082872886904928278119252422145338850649355976197712292426713640967488810793913887907397055721622208512 rfl
  have hInt13 : (1239907133639056449591065989546632078460394846059928132075544670791315608280004638636811301362455693889804658372343015339266521620009007854767224322508962783617574284933104587 : Int) * 1099511627776 < ((647206100130 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1662772199975271234853744268738641760060044802208159613842276904549474935903535189162456026292466902981256730586728929496719012160563609462328096709849568092602944278377791487 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P05AtanPositive.lo) = N3.frac (647206100130) 1099511627776 := root129_rdn_cert (647206100130 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((647206100132 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 443669412805369341431750809653267194892277698865810241676245638546375455344750567191370022340619753030230226339031153698261268339605393688377276273815471522506442074245562367 rfl
  have hInt17 : (1239907133640972247077484004230186776044282663946419091230410420611478902180896815672567155517336116290691082898460028856449598751635295264966816484562399491140630023003274293 : Int) * 1099511627776 ≤ (647206100132 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1662757443375797951921736760255292859559131457762901950356252356823486642641657508876014282071099572096365354897053751996170036247671856741439631229947984477493557925754437632 rfl
  have hBridge18 : (rup q11EdgeS005G000082P05AtanPositive.hi) = N3.frac (647206100132) 1099511627776 := root129_rup_cert (647206100132 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P05AtanValue.lo = N3.frac (323603050065) (549755813888) := by simp only [q11EdgeS005G000082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P05AtanValue.hi = N3.frac (161801525033) (274877906944) := by simp only [q11EdgeS005G000082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (647206100130 : Int) * 549755813888 = (323603050065 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P05AtanPositive.lo) = q11EdgeS005G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (647206100132 : Int) * 274877906944 = (161801525033 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P05AtanPositive.hi) = q11EdgeS005G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P05 : EV := ⟨⟨((103561831083 : Rat) / 1099511627776), ((103561831087 : Rat) / 1099511627776)⟩, ⟨((137619342651 : Rat) / 549755813888), ((275238685303 : Rat) / 1099511627776)⟩, ⟨((323603050065 : Rat) / 549755813888), ((161801525033 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G000082P05AtU_exact : edge q11EdgeS005G000082P05U q11EdgeS005G000082Y = q11EdgeS005G000082P05 := by
  refine q11Edge082_exact q11EdgeS005G000082P05U q11EdgeS005G000082Y q11EdgeS005G000082P05LogArgument q11EdgeS005G000082P05AtanArgument q11EdgeS005G000082P05LogValue q11EdgeS005G000082P05AtanValue q11EdgeS005G000082P05
    q11EdgeS005G000082P05LogArgument_exact q11EdgeS005G000082P05AtanArgument_exact q11EdgeS005G000082P05LogValue_exact q11EdgeS005G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P05U = N3.frac (163880714505467088293) (229797147380543222500) := by simp only [q11EdgeS005G000082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (229797147380543222500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 229797147380543222500 ≤ (163880714505467088293 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P05LogValue.lo = N3.frac (137619342651) (274877906944) := by simp only [q11EdgeS005G000082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P05LogValue.hi = N3.frac (275238685303) (549755813888) := by simp only [q11EdgeS005G000082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (137619342651 : Int) * (549755813888 : Int) = (137619342651 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) = N3.frac (137619342651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (275238685303 : Int) * (1099511627776 : Int) = (275238685303 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) = N3.frac (275238685303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P05AtanValue.lo = N3.frac (323603050065) (549755813888) := by simp only [q11EdgeS005G000082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P05AtanValue.hi = N3.frac (161801525033) (274877906944) := by simp only [q11EdgeS005G000082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((137619342651 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-412136471237 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-412136471237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (163880714505467088293 : Int) * (-412136471237 : Int) * (126332317787331226541049774080000 : Int) = (-67541219380081445313518133928441 : Int) * 229797147380543222500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-67541219380081445313518133928441) (126332317787331226541049774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (323603050065 : Int) * (1579153972341640331763122176 : Int) = (993004075754679721819921875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.lo) = N3.frac (993004075754679721819921875) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-67541219380081445313518133928441 : Int) * 1579153972341640331763122176 + (993004075754679721819921875 : Int) * 126332317787331226541049774080000) * (126332317787331226541049774080000 : Int) = (11899106680292932432075616071559 : Int) * 126332317787331226541049774080000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.lo)) = N3.frac (11899106680292932432075616071559) (126332317787331226541049774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((275238685303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-824272942473 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-824272942473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (163880714505467088293 : Int) * (-824272942473 : Int) * (252664635574662453082099548160000 : Int) = (-135082438759999009912530800768589 : Int) * 229797147380543222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-135082438759999009912530800768589) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (161801525033 : Int) * (789576986170820165881561088 : Int) = (496502037878874154353046875 : Int) * 91918858952217289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.hi) = N3.frac (496502037878874154353046875) (789576986170820165881561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (252664635574662453082099548160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-135082438759999009912530800768589 : Int) * 789576986170820165881561088 + (496502037878874154353046875 : Int) * 252664635574662453082099548160000) * (252664635574662453082099548160000 : Int) = (23798213361240719480444199231411 : Int) * 252664635574662453082099548160000 * 789576986170820165881561088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.hi)) = N3.frac (23798213361240719480444199231411) (252664635574662453082099548160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (126332317787331226541049774080000 : Nat) := by decide +kernel
  have hInt79 : (103561831083 : Int) * 126332317787331226541049774080000 ≤ (11899106680292932432075616071559 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11899106680292932432075616071559 : Int) * 1099511627776 < ((103561831083 : Int)+1) * 126332317787331226541049774080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.lo))) = N3.frac (103561831083) 1099511627776 := root129_rdn_cert (103561831083 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (252664635574662453082099548160000 : Nat) := by decide +kernel
  have hInt83 : ((103561831087 : Int)-1) * 252664635574662453082099548160000 < (23798213361240719480444199231411 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (23798213361240719480444199231411 : Int) * 1099511627776 ≤ (103561831087 : Int) * 252664635574662453082099548160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.hi))) = N3.frac (103561831087) 1099511627776 := root129_rup_cert (103561831087 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P05.g.lo = N3.frac (103561831083) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (103561831083 : Int) * 1099511627776 = (103561831083 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.lo))) = q11EdgeS005G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P05.g.hi = N3.frac (103561831087) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (103561831087 : Int) * 1099511627776 = (103561831087 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P05AtanValue.hi))) = q11EdgeS005G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P05.l.lo = N3.frac (137619342651) (549755813888) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137619342651 : Int) * 549755813888 = (137619342651 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.lo) = q11EdgeS005G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P05.l.hi = N3.frac (275238685303) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (275238685303 : Int) * 1099511627776 = (275238685303 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P05LogValue.hi) = q11EdgeS005G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P05.a.lo = N3.frac (323603050065) (549755813888) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (323603050065 : Int) * 549755813888 = (323603050065 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P05AtanValue.lo = q11EdgeS005G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P05.a.hi = N3.frac (161801525033) (274877906944) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (161801525033 : Int) * 274877906944 = (161801525033 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P05AtanValue.hi = q11EdgeS005G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P05_exact : edge (q11EdgeS005G000082X - pinnedEdge 5) q11EdgeS005G000082Y = q11EdgeS005G000082P05 := by
  rw [q11EdgeS005G000082P05U_exact]
  exact q11EdgeS005G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
