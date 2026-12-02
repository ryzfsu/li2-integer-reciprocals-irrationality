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

def q11EdgeS005G000082P01U : Rat := ((278779288195738699543 : Rat) / 229797147380543222500)
def q11EdgeS005G000082P01LogArgument : Rat := ((137981734586033158547389631766784828408849 : Rat) / 52806728944235102826185559190684506250000)
def q11EdgeS005G000082P01AtanArgument : Rat := ((278779288195738699543 : Rat) / 245486950893750000000)
theorem q11EdgeS005G000082P01U_exact : q11EdgeS005G000082X - pinnedEdge 1 = q11EdgeS005G000082P01U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (12 : Int) * 459594294761086445000) * (229797147380543222500 : Int) = (278779288195738699543 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 1) = N3.frac (278779288195738699543) (229797147380543222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P01U = N3.frac (278779288195738699543) (229797147380543222500) := by simp only [q11EdgeS005G000082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (278779288195738699543 : Int) * 229797147380543222500 = (278779288195738699543 : Int) * 229797147380543222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 1) = q11EdgeS005G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P01LogArgument_exact : q11EdgeS005G000082P01U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P01LogArgument := by
  have hBridge1 : q11EdgeS005G000082P01U = N3.frac (278779288195738699543) (229797147380543222500) := by simp only [q11EdgeS005G000082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (278779288195738699543 : Int) * (278779288195738699543 : Int) * (52806728944235102826185559190684506250000 : Int) = (77717891526922734623600569266784828408849 : Int) * 229797147380543222500 * 229797147380543222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01U * q11EdgeS005G000082P01U) = N3.frac (77717891526922734623600569266784828408849) (52806728944235102826185559190684506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01U ^ 2) = (q11EdgeS005G000082P01U * q11EdgeS005G000082P01U) := pow_two q11EdgeS005G000082P01U
  have hBridge8 : (q11EdgeS005G000082P01U ^ 2) = N3.frac (77717891526922734623600569266784828408849) (52806728944235102826185559190684506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((77717891526922734623600569266784828408849 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 52806728944235102826185559190684506250000) * (52806728944235102826185559190684506250000 : Int) = (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P01U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P01LogArgument = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 = (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P01U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P01AtanArgument_exact : q11EdgeS005G000082P01U / q11EdgeS005G000082Y = q11EdgeS005G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P01U = N3.frac (278779288195738699543) (229797147380543222500) := by simp only [q11EdgeS005G000082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (278779288195738699543 : Int) * 91918858952217289 * (245486950893750000000 : Int) = (278779288195738699543 : Int) * 229797147380543222500 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01U / q11EdgeS005G000082Y) = N3.frac (278779288195738699543) (245486950893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P01AtanArgument = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (278779288195738699543 : Int) * 245486950893750000000 = (278779288195738699543 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P01U / q11EdgeS005G000082Y) = q11EdgeS005G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P01LogK : Int := 1
def q11EdgeS005G000082P01LogDown : Rat := ((1436488536889 : Rat) / 1099511627776)
def q11EdgeS005G000082P01LogUp : Rat := ((718244268445 : Rat) / 549755813888)
def q11EdgeS005G000082P01LogY : Rat := ((336976909113 : Rat) / 2536000164665)
theorem q11EdgeS005G000082P01LogK_exact : logRed q11EdgeS005G000082P01LogArgument = q11EdgeS005G000082P01LogK := by
  have hBridge1 : q11EdgeS005G000082P01LogArgument = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (52806728944235102826185559190684506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (22344651071112688671392110373434477893649 : Int) * 137981734586033158547389631766784828408849 + (-58385621968133279787249751528628576713074 : Int) * 52806728944235102826185559190684506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P01LogArgument.num = (137981734586033158547389631766784828408849 : Int) ∧ q11EdgeS005G000082P01LogArgument.den = (52806728944235102826185559190684506250000 : Nat) := N3.canonical hInt2 (22344651071112688671392110373434477893649) (-58385621968133279787249751528628576713074) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 137981734586033158547389631766784828408849 := by decide +kernel
  have hInt6 : (137981734586033158547389631766784828408849 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 137981734586033158547389631766784828408849 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (137981734586033158547389631766784828408849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P01LogArgument / pow2z (1 : Int)) = N3.frac (137981734586033158547389631766784828408849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (137981734586033158547389631766784828408849 : Int) * 3 ≤ (4 : Int) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (105613457888470205652371118381369012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 105613457888470205652371118381369012500000 ≤ (137981734586033158547389631766784828408849 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 137981734586033158547389631766784828408849 : Int) - (Nat.log2 52806728944235102826185559190684506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G000082P01LogDown_exact : rdn (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK) = q11EdgeS005G000082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogArgument = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105613457888470205652371118381369012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137981734586033158547389631766784828408849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK) = N3.frac (137981734586033158547389631766784828408849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105613457888470205652371118381369012500000 : Nat) := by decide +kernel
  have hInt17 : (1436488536889 : Int) * 105613457888470205652371118381369012500000 ≤ (137981734586033158547389631766784828408849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (137981734586033158547389631766784828408849 : Int) * 1099511627776 < ((1436488536889 : Int)+1) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK)) = N3.frac (1436488536889) 1099511627776 := root129_rdn_cert (1436488536889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P01LogDown = N3.frac (1436488536889) (1099511627776) := by simp only [q11EdgeS005G000082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1436488536889 : Int) * 1099511627776 = (1436488536889 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK)) = q11EdgeS005G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P01LogUp_exact : rup (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK) = q11EdgeS005G000082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogArgument = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52806728944235102826185559190684506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105613457888470205652371118381369012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137981734586033158547389631766784828408849 : Int) * 1 * (105613457888470205652371118381369012500000 : Int) = (137981734586033158547389631766784828408849 : Int) * 52806728944235102826185559190684506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK) = N3.frac (137981734586033158547389631766784828408849) (105613457888470205652371118381369012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105613457888470205652371118381369012500000 : Nat) := by decide +kernel
  have hInt17 : ((1436488536890 : Int)-1) * 105613457888470205652371118381369012500000 < (137981734586033158547389631766784828408849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (137981734586033158547389631766784828408849 : Int) * 1099511627776 ≤ (1436488536890 : Int) * 105613457888470205652371118381369012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK)) = N3.frac (1436488536890) 1099511627776 := root129_rup_cert (1436488536890 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P01LogUp = N3.frac (718244268445) (549755813888) := by simp only [q11EdgeS005G000082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1436488536890 : Int) * 549755813888 = (718244268445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P01LogArgument / pow2z q11EdgeS005G000082P01LogK)) = q11EdgeS005G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P01LogY_exact : logCoordinate q11EdgeS005G000082P01LogDown = q11EdgeS005G000082P01LogY := by
  have hBridge1 : q11EdgeS005G000082P01LogDown = N3.frac (1436488536889) (1099511627776) := by simp only [q11EdgeS005G000082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1436488536889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (336976909113 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P01LogDown - (1 : Rat)) = N3.frac (336976909113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1436488536889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2536000164665 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P01LogDown + (1 : Rat)) = N3.frac (2536000164665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336976909113 : Int) * 1099511627776 * (2536000164665 : Int) = (336976909113 : Int) * 1099511627776 * (2536000164665 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P01LogDown - (1 : Rat)) / (q11EdgeS005G000082P01LogDown + (1 : Rat))) = N3.frac (336976909113) (2536000164665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P01LogDown = ((q11EdgeS005G000082P01LogDown - (1 : Rat)) / (q11EdgeS005G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P01LogDown = N3.frac (336976909113) (2536000164665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (336976909113 : Int) * 2536000164665 = (336976909113 : Int) * 2536000164665 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P01LogDown = q11EdgeS005G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P01LogH0 : Rat := ((852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868 : Rat) / 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125)
def q11EdgeS005G000082P01LogH1 : Rat := ((133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341 : Rat) / 395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375)
def q11EdgeS005G000082P01LogH2 : Rat := ((4148916302153333338387419292521315386719222686049906657209926977698468990688 : Rat) / 20482661584489652738753484408787259419615474978445344639571977051704765828125)
def q11EdgeS005G000082P01LogH3 : Rat := ((461315716303496987318510136639141613014069148896727 : Rat) / 3184841581630012298737725096746553460050311565198125)
def q11EdgeS005G000082P01LogH4 : Rat := ((71766246122468137822205396 : Rat) / 636698386682909804341660275)
def q11EdgeS005G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P01LogP1 : Rat := ((113553437275351062446769 : Rat) / 6431296835180907114562225)
def q11EdgeS005G000082P01LogP2 : Rat := ((12894383117047088120682706580670481436958539361 : Rat) / 41361578982207951931658767490214980000653396950625)
def q11EdgeS005G000082P01LogP3 : Rat := ((1464201524485952237819988787555228866222638842998723941128681053774609 : Rat) / 266008592006359126477317979334899472982019155564225255059376325346815140625)
def q11EdgeS005G000082P01LogP4 : Rat := ((166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321 : Rat) / 1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625)
def q11EdgeS005G000082P01LogP5 : Rat := ((18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849 : Rat) / 11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625)
def q11EdgeS005G000082P01LogP6 : Rat := ((2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881 : Rat) / 70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625)
theorem q11EdgeS005G000082P01LogH6_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 6 0 = q11EdgeS005G000082P01LogH6 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P01LogH5_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 5 1 = q11EdgeS005G000082P01LogH5 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6431296835180907114562225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH6)) = q11EdgeS005G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 5 0 q11EdgeS005G000082P01LogH6 q11EdgeS005G000082P01LogH5 q11EdgeS005G000082P01LogH6_exact hBridge32
theorem q11EdgeS005G000082P01LogH4_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 4 2 = q11EdgeS005G000082P01LogH4 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH4 = N3.frac (71766246122468137822205396) (636698386682909804341660275) := by simp only [q11EdgeS005G000082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70744265186989978260184475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (1 : Int) * (70744265186989978260184475 : Int) = (113553437275351062446769 : Int) * 6431296835180907114562225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH5) = N3.frac (113553437275351062446769) (70744265186989978260184475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70744265186989978260184475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (636698386682909804341660275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70744265186989978260184475 + (113553437275351062446769 : Int) * 9) * (636698386682909804341660275 : Int) = (71766246122468137822205396 : Int) * 9 * 70744265186989978260184475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH5)) = N3.frac (71766246122468137822205396) (636698386682909804341660275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636698386682909804341660275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (636698386682909804341660275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71766246122468137822205396 : Int) * 636698386682909804341660275 = (71766246122468137822205396 : Int) * 636698386682909804341660275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH5)) = q11EdgeS005G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 4 1 q11EdgeS005G000082P01LogH5 q11EdgeS005G000082P01LogH4 q11EdgeS005G000082P01LogH5_exact hBridge32
theorem q11EdgeS005G000082P01LogH3_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 3 3 = q11EdgeS005G000082P01LogH3 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH3 = N3.frac (461315716303496987318510136639141613014069148896727) (3184841581630012298737725096746553460050311565198125) := by simp only [q11EdgeS005G000082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH4 = N3.frac (71766246122468137822205396) (636698386682909804341660275) := by simp only [q11EdgeS005G000082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (636698386682909804341660275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (454977368804287471248246442392364780007187366456875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (71766246122468137822205396 : Int) * (454977368804287471248246442392364780007187366456875 : Int) = (905478214172788010037670606682404715268826062836 : Int) * 6431296835180907114562225 * 636698386682909804341660275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH4) = N3.frac (905478214172788010037670606682404715268826062836) (454977368804287471248246442392364780007187366456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (454977368804287471248246442392364780007187366456875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3184841581630012298737725096746553460050311565198125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 454977368804287471248246442392364780007187366456875 + (905478214172788010037670606682404715268826062836 : Int) * 7) * (3184841581630012298737725096746553460050311565198125 : Int) = (461315716303496987318510136639141613014069148896727 : Int) * 7 * 454977368804287471248246442392364780007187366456875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH4)) = N3.frac (461315716303496987318510136639141613014069148896727) (3184841581630012298737725096746553460050311565198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3184841581630012298737725096746553460050311565198125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3184841581630012298737725096746553460050311565198125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (461315716303496987318510136639141613014069148896727 : Int) * 3184841581630012298737725096746553460050311565198125 = (461315716303496987318510136639141613014069148896727 : Int) * 3184841581630012298737725096746553460050311565198125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH4)) = q11EdgeS005G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 3 2 q11EdgeS005G000082P01LogH4 q11EdgeS005G000082P01LogH3 q11EdgeS005G000082P01LogH4_exact hBridge32
theorem q11EdgeS005G000082P01LogH2_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 2 4 = q11EdgeS005G000082P01LogH2 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH2 = N3.frac (4148916302153333338387419292521315386719222686049906657209926977698468990688) (20482661584489652738753484408787259419615474978445344639571977051704765828125) := by simp only [q11EdgeS005G000082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH3 = N3.frac (461315716303496987318510136639141613014069148896727) (3184841581630012298737725096746553460050311565198125) := by simp only [q11EdgeS005G000082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3184841581630012298737725096746553460050311565198125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (461315716303496987318510136639141613014069148896727 : Int) * (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) = (52383985255402790636722410763863502796127690360837729295531567357515825063 : Int) * 6431296835180907114562225 * 3184841581630012298737725096746553460050311565198125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH3) = N3.frac (52383985255402790636722410763863502796127690360837729295531567357515825063) (20482661584489652738753484408787259419615474978445344639571977051704765828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20482661584489652738753484408787259419615474978445344639571977051704765828125 + (52383985255402790636722410763863502796127690360837729295531567357515825063 : Int) * 5) * (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) = (4148916302153333338387419292521315386719222686049906657209926977698468990688 : Int) * 5 * 20482661584489652738753484408787259419615474978445344639571977051704765828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH3)) = N3.frac (4148916302153333338387419292521315386719222686049906657209926977698468990688) (20482661584489652738753484408787259419615474978445344639571977051704765828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4148916302153333338387419292521315386719222686049906657209926977698468990688 : Int) * 20482661584489652738753484408787259419615474978445344639571977051704765828125 = (4148916302153333338387419292521315386719222686049906657209926977698468990688 : Int) * 20482661584489652738753484408787259419615474978445344639571977051704765828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH3)) = q11EdgeS005G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 2 3 q11EdgeS005G000082P01LogH3 q11EdgeS005G000082P01LogH2 q11EdgeS005G000082P01LogH3_exact hBridge32
theorem q11EdgeS005G000082P01LogH1_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 1 5 = q11EdgeS005G000082P01LogH1 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH1 = N3.frac (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341) (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375) := by simp only [q11EdgeS005G000082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH2 = N3.frac (4148916302153333338387419292521315386719222686049906657209926977698468990688) (20482661584489652738753484408787259419615474978445344639571977051704765828125) := by simp only [q11EdgeS005G000082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20482661584489652738753484408787259419615474978445344639571977051704765828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (4148916302153333338387419292521315386719222686049906657209926977698468990688 : Int) * (131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125 : Int) = (471123707077250013381215907187627609815993669239873070882862822124137601117289012915376203156687072 : Int) * 6431296835180907114562225 * 20482661584489652738753484408787259419615474978445344639571977051704765828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH2) = N3.frac (471123707077250013381215907187627609815993669239873070882862822124137601117289012915376203156687072) (131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125 + (471123707077250013381215907187627609815993669239873070882862822124137601117289012915376203156687072 : Int) * 3) * (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 : Int) = (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341 : Int) * 3 * 131730076624409847954798920772625131526580318259199605696246541692558262278517959248281625748967578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH2)) = N3.frac (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341) (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341 : Int) * 395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 = (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341 : Int) * 395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH2)) = q11EdgeS005G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 1 4 q11EdgeS005G000082P01LogH2 q11EdgeS005G000082P01LogH1 q11EdgeS005G000082P01LogH2_exact hBridge32
theorem q11EdgeS005G000082P01LogH0_exact : hsum (q11EdgeS005G000082P01LogY ^ 2) 0 6 = q11EdgeS005G000082P01LogH0 := by
  have hBridge1 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge8 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P01LogH0 = N3.frac (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868) (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125) := by simp only [q11EdgeS005G000082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P01LogH1 = N3.frac (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341) (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375) := by simp only [q11EdgeS005G000082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113553437275351062446769 : Int) * (133143447745641597994942568494188014356028299266919224908895130158930675081869826287027754358437639341 : Int) * (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) = (5039632047402898339028774051760007170939087338402260560269830394724098976496177911876680803777611101279000152427385277579743 : Int) * 6431296835180907114562225 * 395190229873229543864396762317875394579740954777598817088739625077674786835553877744844877246902734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH1) = N3.frac (5039632047402898339028774051760007170939087338402260560269830394724098976496177911876680803777611101279000152427385277579743) (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 + (5039632047402898339028774051760007170939087338402260560269830394724098976496177911876680803777611101279000152427385277579743 : Int) * 1) * (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) = (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868 : Int) * 1 * 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH1)) = N3.frac (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868) (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868 : Int) * 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 = (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868 : Int) * 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P01LogY ^ 2) * q11EdgeS005G000082P01LogH1)) = q11EdgeS005G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 0 5 q11EdgeS005G000082P01LogH1 q11EdgeS005G000082P01LogH0 q11EdgeS005G000082P01LogH1_exact hBridge32
theorem q11EdgeS005G000082P01LogP0_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P01LogP0 := by
  have hBridge1 : q11EdgeS005G000082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P01LogP1_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P01LogP1 := by
  have hBridge1 : q11EdgeS005G000082P01LogP1 = N3.frac (113553437275351062446769) (6431296835180907114562225) := by simp only [q11EdgeS005G000082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (113553437275351062446769 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 1 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP0 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113553437275351062446769 : Int) * 6431296835180907114562225 = (113553437275351062446769 : Int) * 6431296835180907114562225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP0 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 0 q11EdgeS005G000082P01LogP0 q11EdgeS005G000082P01LogP1 q11EdgeS005G000082P01LogP0_exact hBridge19
theorem q11EdgeS005G000082P01LogP2_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P01LogP2 := by
  have hBridge1 : q11EdgeS005G000082P01LogP2 = N3.frac (12894383117047088120682706580670481436958539361) (41361578982207951931658767490214980000653396950625) := by simp only [q11EdgeS005G000082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP1 = N3.frac (113553437275351062446769) (6431296835180907114562225) := by simp only [q11EdgeS005G000082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41361578982207951931658767490214980000653396950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113553437275351062446769 : Int) * (113553437275351062446769 : Int) * (41361578982207951931658767490214980000653396950625 : Int) = (12894383117047088120682706580670481436958539361 : Int) * 6431296835180907114562225 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP1 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (12894383117047088120682706580670481436958539361) (41361578982207951931658767490214980000653396950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41361578982207951931658767490214980000653396950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41361578982207951931658767490214980000653396950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12894383117047088120682706580670481436958539361 : Int) * 41361578982207951931658767490214980000653396950625 = (12894383117047088120682706580670481436958539361 : Int) * 41361578982207951931658767490214980000653396950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP1 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 1 q11EdgeS005G000082P01LogP1 q11EdgeS005G000082P01LogP2 q11EdgeS005G000082P01LogP1_exact hBridge19
theorem q11EdgeS005G000082P01LogP3_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P01LogP3 := by
  have hBridge1 : q11EdgeS005G000082P01LogP3 = N3.frac (1464201524485952237819988787555228866222638842998723941128681053774609) (266008592006359126477317979334899472982019155564225255059376325346815140625) := by simp only [q11EdgeS005G000082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP2 = N3.frac (12894383117047088120682706580670481436958539361) (41361578982207951931658767490214980000653396950625) := by simp only [q11EdgeS005G000082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (41361578982207951931658767490214980000653396950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (266008592006359126477317979334899472982019155564225255059376325346815140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12894383117047088120682706580670481436958539361 : Int) * (113553437275351062446769 : Int) * (266008592006359126477317979334899472982019155564225255059376325346815140625 : Int) = (1464201524485952237819988787555228866222638842998723941128681053774609 : Int) * 41361578982207951931658767490214980000653396950625 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP2 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (1464201524485952237819988787555228866222638842998723941128681053774609) (266008592006359126477317979334899472982019155564225255059376325346815140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266008592006359126477317979334899472982019155564225255059376325346815140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (266008592006359126477317979334899472982019155564225255059376325346815140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1464201524485952237819988787555228866222638842998723941128681053774609 : Int) * 266008592006359126477317979334899472982019155564225255059376325346815140625 = (1464201524485952237819988787555228866222638842998723941128681053774609 : Int) * 266008592006359126477317979334899472982019155564225255059376325346815140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP2 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 2 q11EdgeS005G000082P01LogP2 q11EdgeS005G000082P01LogP3 q11EdgeS005G000082P01LogP2_exact hBridge19
theorem q11EdgeS005G000082P01LogP4_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P01LogP4 := by
  have hBridge1 : q11EdgeS005G000082P01LogP4 = N3.frac (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321) (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625) := by simp only [q11EdgeS005G000082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP3 = N3.frac (1464201524485952237819988787555228866222638842998723941128681053774609) (266008592006359126477317979334899472982019155564225255059376325346815140625) := by simp only [q11EdgeS005G000082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (266008592006359126477317979334899472982019155564225255059376325346815140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1464201524485952237819988787555228866222638842998723941128681053774609 : Int) * (113553437275351062446769 : Int) * (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 : Int) = (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321 : Int) * 266008592006359126477317979334899472982019155564225255059376325346815140625 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP3 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321) (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321 : Int) * 1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 = (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321 : Int) * 1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP3 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 3 q11EdgeS005G000082P01LogP3 q11EdgeS005G000082P01LogP4 q11EdgeS005G000082P01LogP3_exact hBridge19
theorem q11EdgeS005G000082P01LogP5_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P01LogP5 := by
  have hBridge1 : q11EdgeS005G000082P01LogP5 = N3.frac (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849) (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625) := by simp only [q11EdgeS005G000082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP4 = N3.frac (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321) (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625) := by simp only [q11EdgeS005G000082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (166265115969188980225686917786433937901217070426930069324919428015193378551370402498586288321 : Int) * (113553437275351062446769 : Int) * (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 : Int) = (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849 : Int) * 1710780215901426596815570399644482227617926211158436437613591450552704704915817652575086048687890625 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP4 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849) (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849 : Int) * 11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 = (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849 : Int) * 11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP4 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 4 q11EdgeS005G000082P01LogP4 q11EdgeS005G000082P01LogP5 q11EdgeS005G000082P01LogP4_exact hBridge19
theorem q11EdgeS005G000082P01LogP6_exact : (q11EdgeS005G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P01LogP6 := by
  have hBridge1 : q11EdgeS005G000082P01LogP6 = N3.frac (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881) (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625) := by simp only [q11EdgeS005G000082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P01LogP5 = N3.frac (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849) (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625) := by simp only [q11EdgeS005G000082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge10 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge9.trans hBridge8
  have hInt11 : (11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18879975417286271137103229780864489620578957396518442167265708125118604064791167118195653105292900618716444348884849 : Int) * (113553437275351062446769 : Int) * (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 : Int) = (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881 : Int) * 11002535388216953856593666390951169675351062404849563090721081545672336572046571976790817091977995944477489408439955556640625 * 6431296835180907114562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P01LogP5 * (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881) (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881 : Int) * 70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 = (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881 : Int) * 70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P01LogP5 * (q11EdgeS005G000082P01LogY ^ 2)) = q11EdgeS005G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01LogY ^ 2) 5 q11EdgeS005G000082P01LogP5 q11EdgeS005G000082P01LogP6 q11EdgeS005G000082P01LogP5_exact hBridge19
def q11EdgeS005G000082P01LogPositive : QI := ⟨((33001934059 : Rat) / 34359738368), ((264015472477 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P01LogPositive_exact : logPos q11EdgeS005G000082P01LogArgument q11EdgeS005G000082P01LogK = q11EdgeS005G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P01LogArgument q11EdgeS005G000082P01LogK q11EdgeS005G000082P01LogDown q11EdgeS005G000082P01LogUp q11EdgeS005G000082P01LogY q11EdgeS005G000082P01LogH0 q11EdgeS005G000082P01LogP6 q11EdgeS005G000082P01LogPositive
    q11EdgeS005G000082P01LogDown_exact q11EdgeS005G000082P01LogUp_exact q11EdgeS005G000082P01LogY_exact q11EdgeS005G000082P01LogH0_exact q11EdgeS005G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01LogDown = N3.frac (1436488536889) (1099511627776) := by simp only [q11EdgeS005G000082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P01LogUp = N3.frac (718244268445) (549755813888) := by simp only [q11EdgeS005G000082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P01LogY = N3.frac (336976909113) (2536000164665) := by simp only [q11EdgeS005G000082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P01LogH0 = N3.frac (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868) (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125) := by simp only [q11EdgeS005G000082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P01LogP6 = N3.frac (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881) (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625) := by simp only [q11EdgeS005G000082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1436488536889 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2536000164665 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2536000164665 ≤ (336976909113 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (336976909113 : Int) * (852234856940108345296741086155000072172970892511818618545793109411494015024082220124769596886083298826045684602303963138907868 : Int) * (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) = (287183467930037447157432742004346361951139652861149594900046940858658683618313610797223743969947339603051616257416446137059458829116601084 : Int) * 2536000164665 * 847195224892705446957712312103240065002031805173416357985523279016769916047586042212892916082305687724766684449876577861328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0) = N3.frac (287183467930037447157432742004346361951139652861149594900046940858658683618313610797223743969947339603051616257416446137059458829116601084) (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (287183467930037447157432742004346361951139652861149594900046940858658683618313610797223743969947339603051616257416446137059458829116601084 : Int) * (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) = (574366935860074894314865484008692723902279305722299189800093881717317367236627221594447487939894679206103232514832892274118917658233202168 : Int) * 1 * 2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) = N3.frac (574366935860074894314865484008692723902279305722299189800093881717317367236627221594447487939894679206103232514832892274118917658233202168) (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (179448819761566901238035608980388752057362949030356204029015824736095864194642686643468512828058587872049008304167120895317784914843135863429903566874283447265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336976909113 : Int) * (2143886104306986590650625618244811621111103903332681079259298420273385781259777372061379942203069305509830532857735666028681813166573102881 : Int) * (179448819761566901238035608980388752057362949030356204029015824736095864194642686643468512828058587872049008304167120895317784914843135863429903566874283447265625 : Int) = (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 2536000164665 * 70760571021205628561202989727877937112122411065741082763706794735929222792924769497835703259835374838823742298602364075693810879622148016738525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) = N3.frac (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553) (179448819761566901238035608980388752057362949030356204029015824736095864194642686643468512828058587872049008304167120895317784914843135863429903566874283447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2536000164665 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (336976909113 : Int) * (336976909113 : Int) * (6431296835180907114562225 : Int) = (113553437275351062446769 : Int) * 2536000164665 * 2536000164665 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) = N3.frac (113553437275351062446769) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082P01LogY ^ 2) = (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogY) := pow_two q11EdgeS005G000082P01LogY
  have hBridge38 : (q11EdgeS005G000082P01LogY ^ 2) = N3.frac (113553437275351062446769) (6431296835180907114562225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6431296835180907114562225 - (113553437275351062446769 : Int) * 1) * (6431296835180907114562225 : Int) = (6317743397905556052115456 : Int) * 1 * 6431296835180907114562225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2)) = N3.frac (6317743397905556052115456) (6431296835180907114562225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (179448819761566901238035608980388752057362949030356204029015824736095864194642686643468512828058587872049008304167120895317784914843135863429903566874283447265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6431296835180907114562225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (176280402750014412985035407853702668210519992796613001459144337882753385202667652859720139614002196108473653831452443710121030864550233148363922368102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6317743397905556052115456 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 6431296835180907114562225 * (176280402750014412985035407853702668210519992796613001459144337882753385202667652859720139614002196108473653831452443710121030864550233148363922368102400000000000 : Int) = (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 179448819761566901238035608980388752057362949030356204029015824736095864194642686643468512828058587872049008304167120895317784914843135863429903566874283447265625 * (6317743397905556052115456 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))) = N3.frac (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553) (176280402750014412985035407853702668210519992796613001459144337882753385202667652859720139614002196108473653831452443710121030864550233148363922368102400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (176280402750014412985035407853702668210519992796613001459144337882753385202667652859720139614002196108473653831452443710121030864550233148363922368102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * (88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 : Int) = (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 1 * 176280402750014412985035407853702668210519992796613001459144337882753385202667652859720139614002196108473653831452443710121030864550233148363922368102400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2)))) = N3.frac (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553) (88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G000082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G000082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((718244268445 : Int) * 1099511627776 - (1436488536889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1436488536889 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1436488536889 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1436488536889 : Int) = (1 : Int) * 1099511627776 * (1436488536889 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) / q11EdgeS005G000082P01LogDown) = N3.frac (1) (1436488536889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((574366935860074894314865484008692723902279305722299189800093881717317367236627221594447487939894679206103232514832892274118917658233202168 : Int) * 88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 - (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125) * (138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000 : Int) = (37027580784632411806088616635119928607665336731847076353217770268190890541282331466840954026685954884012610573672871362571394890290860647587048328734325698627627 : Int) * 2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 * 88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) = N3.frac (37027580784632411806088616635119928607665336731847076353217770268190890541282331466840954026685954884012610573672871362571394890290860647587048328734325698627627) (138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((37027580784632411806088616635119928607665336731847076353217770268190890541282331466840954026685954884012610573672871362571394890290860647587048328734325698627627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000) * (1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000 : Int) = (1299146928488029495735639118001066854266639051070882406009914381768379659187712682449342926786173904701872762951385986082775534492687655408987761943472417521857073891283 : Int) * 138506030732154181631099249027909239308265708625910215432184836907877659802096012961208681125287439799515013724712634343666524250718040330857367574937600000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogK : Rat) * L2.lo)) = N3.frac (1299146928488029495735639118001066854266639051070882406009914381768379659187712682449342926786173904701872762951385986082775534492687655408987761943472417521857073891283) (1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((574366935860074894314865484008692723902279305722299189800093881717317367236627221594447487939894679206103232514832892274118917658233202168 : Int) * 88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 + (722440112919679058208585604495871320230962652108436409848175353128609197024362498147741614241124878352426193598833551690325633006628351219201135454553 : Int) * 2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125) * (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) = (51838613101664113025370651145285676710513305233602142563781998578799218311561144520484530629210399940278604267892695159434820473844637691851032405592540974078711 : Int) * 2148487229831302720442100846785514677325177961479351082731891623272719246393096429027652076170739250762874380963593096395254818535595703125 * 88140201375007206492517703926851334105259996398306500729572168941376692601333826429860069807001098054236826915726221855060515432275116574181961184051200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) = N3.frac (51838613101664113025370651145285676710513305233602142563781998578799218311561144520484530629210399940278604267892695159434820473844637691851032405592540974078711) (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1436488536889 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((51838613101664113025370651145285676710513305233602142563781998578799218311561144520484530629210399940278604267892695159434820473844637691851032405592540974078711 : Int) * 1436488536889 + (1 : Int) * 193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000) * (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) = (51838613101799100836303666269858928788936750331888070896244572449312745751772127749225988770436064316917797151007411882886356964862424132045911281486300974078711 : Int) * 193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 * 1436488536889 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) / q11EdgeS005G000082P01LogDown)) = N3.frac (51838613101799100836303666269858928788936750331888070896244572449312745751772127749225988770436064316917797151007411882886356964862424132045911281486300974078711) (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((51838613101799100836303666269858928788936750331888070896244572449312745751772127749225988770436064316917797151007411882886356964862424132045911281486300974078711 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000) * (9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000 : Int) = (9094028499578009414874742938493602969734091416868307551872685148253744201012324835119994328167214495874331728425365691202755164186597616842659292354758595136555841194299 : Int) * 193908443025015854283538948639072935031571992076274301605058771671028723722934418145692153575402415719321019214597688081133133951005256463200314604912640000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) / q11EdgeS005G000082P01LogDown)) + ((q11EdgeS005G000082P01LogK : Rat) * L2.hi)) = N3.frac (9094028499578009414874742938493602969734091416868307551872685148253744201012324835119994328167214495874331728425365691202755164186597616842659292354758595136555841194299) (9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1056061889888 : Int) * 1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000 ≤ (1299146928488029495735639118001066854266639051070882406009914381768379659187712682449342926786173904701872762951385986082775534492687655408987761943472417521857073891283 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1299146928488029495735639118001066854266639051070882406009914381768379659187712682449342926786173904701872762951385986082775534492687655408987761943472417521857073891283 : Int) * 1099511627776 < ((1056061889888 : Int)+1) * 1352597956368693179991203603788176165119782310799904447579930047928492771504843876574303526614135154292138805905396819762368400885918362606028980224000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogK : Rat) * L2.lo))) = N3.frac (1056061889888) 1099511627776 := root129_rdn_cert (1056061889888 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1056061889908 : Int)-1) * 9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000 < (9094028499578009414874742938493602969734091416868307551872685148253744201012324835119994328167214495874331728425365691202755164186597616842659292354758595136555841194299 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (9094028499578009414874742938493602969734091416868307551872685148253744201012324835119994328167214495874331728425365691202755164186597616842659292354758595136555841194299 : Int) * 1099511627776 ≤ (1056061889908 : Int) * 9468185694580852259938425226517233155838476175599331133059510335499449400533907136020124686298946080044971641337777738336578806201428538242202861568000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) / q11EdgeS005G000082P01LogDown)) + ((q11EdgeS005G000082P01LogK : Rat) * L2.hi))) = N3.frac (1056061889908) 1099511627776 := root129_rup_cert (1056061889908 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082P01LogPositive.lo = N3.frac (33001934059) (34359738368) := by simp only [q11EdgeS005G000082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082P01LogPositive.hi = N3.frac (264015472477) (274877906944) := by simp only [q11EdgeS005G000082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1056061889888 : Int) * 34359738368 = (33001934059 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogK : Rat) * L2.lo))) = q11EdgeS005G000082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1056061889908 : Int) * 274877906944 = (264015472477 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P01LogY * q11EdgeS005G000082P01LogP6) / ((1 : Rat) - (q11EdgeS005G000082P01LogY ^ 2))))) + ((q11EdgeS005G000082P01LogUp - q11EdgeS005G000082P01LogDown) / q11EdgeS005G000082P01LogDown)) + ((q11EdgeS005G000082P01LogK : Rat) * L2.hi))) = q11EdgeS005G000082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082P01LogValue : QI := ⟨((33001934059 : Rat) / 34359738368), ((264015472477 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P01LogValue_exact : logI q11EdgeS005G000082P01LogArgument = q11EdgeS005G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P01LogArgument q11EdgeS005G000082P01LogK q11EdgeS005G000082P01LogPositive q11EdgeS005G000082P01LogValue q11EdgeS005G000082P01LogK_exact q11EdgeS005G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01LogArgument = N3.frac (137981734586033158547389631766784828408849) (52806728944235102826185559190684506250000) := by simp only [q11EdgeS005G000082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (52806728944235102826185559190684506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 52806728944235102826185559190684506250000 < (137981734586033158547389631766784828408849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P01LogPositive.lo = N3.frac (33001934059) (34359738368) := by simp only [q11EdgeS005G000082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P01LogPositive.hi = N3.frac (264015472477) (274877906944) := by simp only [q11EdgeS005G000082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P01LogValue.lo = N3.frac (33001934059) (34359738368) := by simp only [q11EdgeS005G000082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P01LogValue.hi = N3.frac (264015472477) (274877906944) := by simp only [q11EdgeS005G000082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (33001934059 : Int) * 34359738368 = (33001934059 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P01LogPositive.lo = q11EdgeS005G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (264015472477 : Int) * 274877906944 = (264015472477 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P01LogPositive.hi = q11EdgeS005G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P01AtanMagnitude : Rat := ((278779288195738699543 : Rat) / 245486950893750000000)
def q11EdgeS005G000082P01AtanReduced : Rat := ((245486950893750000000 : Rat) / 278779288195738699543)
def q11EdgeS005G000082P01AtanRatio : Rat := ((145609938987783901371 : Rat) / 1851578005464204798172)
def q11EdgeS005G000082P01AtanDown : Rat := ((43233344899 : Rat) / 549755813888)
def q11EdgeS005G000082P01AtanUp : Rat := ((86466689799 : Rat) / 1099511627776)
def q11EdgeS005G000082P01AtanIndex : Nat := 3
theorem q11EdgeS005G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P01AtanArgument = q11EdgeS005G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P01AtanArgument = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 245486950893750000000 ≤ (278779288195738699543 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P01AtanMagnitude = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (278779288195738699543 : Int) * 245486950893750000000 = (278779288195738699543 : Int) * 245486950893750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P01AtanArgument = q11EdgeS005G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P01AtanMagnitude = q11EdgeS005G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P01AtanMagnitude = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 245486950893750000000 < (278779288195738699543 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (245486950893750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 245486950893750000000 * (278779288195738699543 : Int) = (245486950893750000000 : Int) * 1 * (278779288195738699543 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G000082P01AtanMagnitude) = N3.frac (245486950893750000000) (278779288195738699543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G000082P01AtanReduced = N3.frac (245486950893750000000) (278779288195738699543) := by simp only [q11EdgeS005G000082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (245486950893750000000 : Int) * 278779288195738699543 = (245486950893750000000 : Int) * 278779288195738699543 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G000082P01AtanMagnitude) = q11EdgeS005G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G000082P01AtanIndex_exact : atIdx q11EdgeS005G000082P01AtanReduced = q11EdgeS005G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P01AtanReduced = N3.frac (245486950893750000000) (278779288195738699543) := by simp only [q11EdgeS005G000082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (278779288195738699543 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 278779288195738699543 ≤ (245486950893750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (278779288195738699543 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 278779288195738699543 ≤ (245486950893750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (278779288195738699543 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 278779288195738699543 ≤ (245486950893750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P01AtanIndex]
theorem q11EdgeS005G000082P01AtanRatio_exact : (q11EdgeS005G000082P01AtanReduced - (q11EdgeS005G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P01AtanReduced * ((q11EdgeS005G000082P01AtanIndex : Rat) / 4)) = q11EdgeS005G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P01AtanReduced = N3.frac (245486950893750000000) (278779288195738699543) := by simp only [q11EdgeS005G000082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1115117152782954798172 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((245486950893750000000 : Int) * 4 - (3 : Int) * 278779288195738699543) * (1115117152782954798172 : Int) = (145609938987783901371 : Int) * 278779288195738699543 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P01AtanReduced - ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (145609938987783901371) (1115117152782954798172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (245486950893750000000 : Int) * (3 : Int) * (278779288195738699543 : Int) = (184115213170312500000 : Int) * 278779288195738699543 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P01AtanReduced * ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (184115213170312500000) (278779288195738699543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 278779288195738699543 + (184115213170312500000 : Int) * 1) * (278779288195738699543 : Int) = (462894501366051199543 : Int) * 1 * 278779288195738699543 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P01AtanReduced * ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (462894501366051199543) (278779288195738699543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1115117152782954798172 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (278779288195738699543 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1851578005464204798172 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (462894501366051199543 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (145609938987783901371 : Int) * 278779288195738699543 * (1851578005464204798172 : Int) = (145609938987783901371 : Int) * 1115117152782954798172 * (462894501366051199543 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P01AtanReduced - ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P01AtanReduced * ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (145609938987783901371) (1851578005464204798172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P01AtanRatio = N3.frac (145609938987783901371) (1851578005464204798172) := by simp only [q11EdgeS005G000082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1851578005464204798172 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1851578005464204798172 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (145609938987783901371 : Int) * 1851578005464204798172 = (145609938987783901371 : Int) * 1851578005464204798172 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P01AtanReduced - ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P01AtanReduced * ((q11EdgeS005G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P01AtanDown_exact : rdn q11EdgeS005G000082P01AtanRatio = q11EdgeS005G000082P01AtanDown := by
  have hBridge1 : q11EdgeS005G000082P01AtanRatio = N3.frac (145609938987783901371) (1851578005464204798172) := by simp only [q11EdgeS005G000082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1851578005464204798172 : Nat) := by decide +kernel
  have hInt3 : (86466689798 : Int) * 1851578005464204798172 ≤ (145609938987783901371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (145609938987783901371 : Int) * 1099511627776 < ((86466689798 : Int)+1) * 1851578005464204798172 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P01AtanRatio) = N3.frac (86466689798) 1099511627776 := root129_rdn_cert (86466689798 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86466689798 : Int) * 549755813888 = (43233344899 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P01AtanRatio) = q11EdgeS005G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P01AtanUp_exact : rup q11EdgeS005G000082P01AtanRatio = q11EdgeS005G000082P01AtanUp := by
  have hBridge1 : q11EdgeS005G000082P01AtanRatio = N3.frac (145609938987783901371) (1851578005464204798172) := by simp only [q11EdgeS005G000082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1851578005464204798172 : Nat) := by decide +kernel
  have hInt3 : ((86466689799 : Int)-1) * 1851578005464204798172 < (145609938987783901371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (145609938987783901371 : Int) * 1099511627776 ≤ (86466689799 : Int) * 1851578005464204798172 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P01AtanRatio) = N3.frac (86466689799) 1099511627776 := root129_rup_cert (86466689799 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P01AtanUp = N3.frac (86466689799) (1099511627776) := by simp only [q11EdgeS005G000082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86466689799 : Int) * 1099511627776 = (86466689799 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P01AtanRatio) = q11EdgeS005G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P01AtanH0 : Rat := ((8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G000082P01AtanH1 : Rat := ((9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G000082P01AtanH2 : Rat := ((19047532587587252218050043434658965104985244509980781239384839259593592317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G000082P01AtanH3 : Rat := ((8999763601766708282212840227795183210874495443439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G000082P01AtanH4 : Rat := ((3307723904939827226560175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P01AtanP1 : Rat := ((1869122111155889320201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G000082P01AtanP2 : Rat := ((3493617466411848671537197608774729906680401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G000082P01AtanP3 : Rat := ((6529997654390803836237435449634793959545799517146302880460080601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G000082P01AtanP4 : Rat := ((12205363001617944580632120597664617006587480198741574117223897703666638842007557520801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G000082P01AtanP5 : Rat := ((22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G000082P01AtanP6 : Rat := ((42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G000082P01AtanH6_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 6 0 = q11EdgeS005G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P01AtanH5_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 5 1 = q11EdgeS005G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1869122111155889320201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH6)) = q11EdgeS005G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 5 0 q11EdgeS005G000082P01AtanH6 q11EdgeS005G000082P01AtanH5 q11EdgeS005G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89354feb8c066d63 : q11EdgeS005G000082P01AtanH4 = N3.frac (3307723904939827226560175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanH4_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 4 2 = q11EdgeS005G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH4 = N3.frac (3307723904939827226560175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89354feb8c066d63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1869122111155889320201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1869122111155889320201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH5) = N3.frac (-1869122111155889320201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1869122111155889320201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307723904939827226560175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH5)) = N3.frac (3307723904939827226560175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307723904939827226560175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307723904939827226560175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH5)) = q11EdgeS005G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 4 1 q11EdgeS005G000082P01AtanH5 q11EdgeS005G000082P01AtanH4 q11EdgeS005G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5ece081e8fb6985 : q11EdgeS005G000082P01AtanH3 = N3.frac (8999763601766708282212840227795183210874495443439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanH3_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 3 3 = q11EdgeS005G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH3 = N3.frac (8999763601766708282212840227795183210874495443439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ece081e8fb6985
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH4 = N3.frac (3307723904939827226560175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89354feb8c066d63
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1869122111155889320201 : Int) * (3307723904939827226560175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6182539888321932024637096376688281892369595175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH4) = N3.frac (-6182539888321932024637096376688281892369595175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6182539888321932024637096376688281892369595175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8999763601766708282212840227795183210874495443439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH4)) = N3.frac (8999763601766708282212840227795183210874495443439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8999763601766708282212840227795183210874495443439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8999763601766708282212840227795183210874495443439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH4)) = q11EdgeS005G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 3 2 q11EdgeS005G000082P01AtanH4 q11EdgeS005G000082P01AtanH3 q11EdgeS005G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5fae9047a0d8a4c9 : q11EdgeS005G000082P01AtanH2 = N3.frac (19047532587587252218050043434658965104985244509980781239384839259593592317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanH2_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 2 4 = q11EdgeS005G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH2 = N3.frac (19047532587587252218050043434658965104985244509980781239384839259593592317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fae9047a0d8a4c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH3 = N3.frac (8999763601766708282212840227795183210874495443439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ece081e8fb6985
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1869122111155889320201 : Int) * (8999763601766708282212840227795183210874495443439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16821657143238120143819963114589889841845912175106058305135577755611239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH3) = N3.frac (-16821657143238120143819963114589889841845912175106058305135577755611239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16821657143238120143819963114589889841845912175106058305135577755611239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19047532587587252218050043434658965104985244509980781239384839259593592317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH3)) = N3.frac (19047532587587252218050043434658965104985244509980781239384839259593592317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19047532587587252218050043434658965104985244509980781239384839259593592317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19047532587587252218050043434658965104985244509980781239384839259593592317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH3)) = q11EdgeS005G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 2 3 q11EdgeS005G000082P01AtanH3 q11EdgeS005G000082P01AtanH2 q11EdgeS005G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_340c15af6ba79e26 : q11EdgeS005G000082P01AtanH1 = N3.frac (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanH1_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 1 5 = q11EdgeS005G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH1 = N3.frac (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_340c15af6ba79e26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH2 = N3.frac (19047532587587252218050043434658965104985244509980781239384839259593592317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fae9047a0d8a4c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1869122111155889320201 : Int) * (19047532587587252218050043434658965104985244509980781239384839259593592317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35602164322421684169076500727276806114932866074832768762384858445269849113228122460832666495717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH2) = N3.frac (-35602164322421684169076500727276806114932866074832768762384858445269849113228122460832666495717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35602164322421684169076500727276806114932866074832768762384858445269849113228122460832666495717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH2)) = N3.frac (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH2)) = q11EdgeS005G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 1 4 q11EdgeS005G000082P01AtanH2 q11EdgeS005G000082P01AtanH1 q11EdgeS005G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d35501d4def5993f : q11EdgeS005G000082P01AtanH0 = N3.frac (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanH0_exact : hsum (-q11EdgeS005G000082P01AtanDown ^ 2) 0 6 = q11EdgeS005G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge8 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (-1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P01AtanH0 = N3.frac (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d35501d4def5993f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P01AtanH1 = N3.frac (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_340c15af6ba79e26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1869122111155889320201 : Int) * (9601370595398871851636587837654882148440237928151471720647119270596385554311146234088078311675163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17946134077262017377464058615348360418060077001777864213346975464215251595146192311797670245120688353994585961605867763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH1) = N3.frac (-17946134077262017377464058615348360418060077001777864213346975464215251595146192311797670245120688353994585961605867763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17946134077262017377464058615348360418060077001777864213346975464215251595146192311797670245120688353994585961605867763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH1)) = N3.frac (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P01AtanDown ^ 2)) * q11EdgeS005G000082P01AtanH1)) = q11EdgeS005G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P01AtanDown ^ 2) 0 5 q11EdgeS005G000082P01AtanH1 q11EdgeS005G000082P01AtanH0 q11EdgeS005G000082P01AtanH1_exact hBridge33
theorem q11EdgeS005G000082P01AtanP0_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27f7f1da4d04c8b0 : q11EdgeS005G000082P01AtanP1 = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP1_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP1 = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27f7f1da4d04c8b0
  have hBridge2 : q11EdgeS005G000082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP0 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1869122111155889320201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1869122111155889320201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP0 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 0 q11EdgeS005G000082P01AtanP0 q11EdgeS005G000082P01AtanP1 q11EdgeS005G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c26140a1ebd28a13 : q11EdgeS005G000082P01AtanP2 = N3.frac (3493617466411848671537197608774729906680401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP2_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP2 = N3.frac (3493617466411848671537197608774729906680401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c26140a1ebd28a13
  have hBridge2 : q11EdgeS005G000082P01AtanP1 = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27f7f1da4d04c8b0
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1869122111155889320201 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3493617466411848671537197608774729906680401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP1 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (3493617466411848671537197608774729906680401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3493617466411848671537197608774729906680401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3493617466411848671537197608774729906680401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP1 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 1 q11EdgeS005G000082P01AtanP1 q11EdgeS005G000082P01AtanP2 q11EdgeS005G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dfc252696734e0af : q11EdgeS005G000082P01AtanP3 = N3.frac (6529997654390803836237435449634793959545799517146302880460080601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP3_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP3 = N3.frac (6529997654390803836237435449634793959545799517146302880460080601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc252696734e0af
  have hBridge2 : q11EdgeS005G000082P01AtanP2 = N3.frac (3493617466411848671537197608774729906680401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c26140a1ebd28a13
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3493617466411848671537197608774729906680401 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6529997654390803836237435449634793959545799517146302880460080601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP2 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (6529997654390803836237435449634793959545799517146302880460080601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6529997654390803836237435449634793959545799517146302880460080601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6529997654390803836237435449634793959545799517146302880460080601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP2 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 2 q11EdgeS005G000082P01AtanP2 q11EdgeS005G000082P01AtanP3 q11EdgeS005G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1c23b6c8f8f6b78 : q11EdgeS005G000082P01AtanP4 = N3.frac (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP4_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP4 = N3.frac (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c1c23b6c8f8f6b78
  have hBridge2 : q11EdgeS005G000082P01AtanP3 = N3.frac (6529997654390803836237435449634793959545799517146302880460080601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc252696734e0af
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6529997654390803836237435449634793959545799517146302880460080601 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP3 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP3 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 3 q11EdgeS005G000082P01AtanP3 q11EdgeS005G000082P01AtanP4 q11EdgeS005G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfefd371c9008aaf : q11EdgeS005G000082P01AtanP5 = N3.frac (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP5_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP5 = N3.frac (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cfefd371c9008aaf
  have hBridge2 : q11EdgeS005G000082P01AtanP4 = N3.frac (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c1c23b6c8f8f6b78
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12205363001617944580632120597664617006587480198741574117223897703666638842007557520801 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP4 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP4 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 4 q11EdgeS005G000082P01AtanP4 q11EdgeS005G000082P01AtanP5 q11EdgeS005G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a26ee56e9ff4f456 : q11EdgeS005G000082P01AtanP6 = N3.frac (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanP6_exact : (q11EdgeS005G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P01AtanP6 = N3.frac (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a26ee56e9ff4f456
  have hBridge2 : q11EdgeS005G000082P01AtanP5 = N3.frac (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cfefd371c9008aaf
  have hBridge3 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43233344899 : Int) * (43233344899 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1869122111155889320201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P01AtanDown ^ 2) = (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanDown) := pow_two q11EdgeS005G000082P01AtanDown
  have hBridge10 : (q11EdgeS005G000082P01AtanDown ^ 2) = N3.frac (1869122111155889320201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22813313861008114731160777209711103920194278868590496384467865500336130530983918665436631514933072807001001 : Int) * (1869122111155889320201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P01AtanP5 * (q11EdgeS005G000082P01AtanDown ^ 2)) = N3.frac (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P01AtanP5 * (q11EdgeS005G000082P01AtanDown ^ 2)) = q11EdgeS005G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P01AtanDown ^ 2) 5 q11EdgeS005G000082P01AtanP5 q11EdgeS005G000082P01AtanP6 q11EdgeS005G000082P01AtanP5_exact hBridge19
def q11EdgeS005G000082P01AtanSeries : QI := ⟨((1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981 : Rat) / (45045 * 2 ^ 507)), ((1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G000082P01AtanShifted : QI := ⟨((1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082P01AtanPositive : QI := ⟨((1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G000082P01AtanValue : QI := ⟨((466641387323 : Rat) / 549755813888), ((116660346831 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5933db03d475cf83 : q11EdgeS005G000082P01AtanSeries.lo = N3.frac (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94615e01895db7a6 : q11EdgeS005G000082P01AtanSeries.hi = N3.frac (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanSeries_exact : atser q11EdgeS005G000082P01AtanRatio = q11EdgeS005G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P01AtanRatio q11EdgeS005G000082P01AtanDown q11EdgeS005G000082P01AtanUp q11EdgeS005G000082P01AtanH0 q11EdgeS005G000082P01AtanP6 q11EdgeS005G000082P01AtanSeries
    q11EdgeS005G000082P01AtanDown_exact q11EdgeS005G000082P01AtanUp_exact q11EdgeS005G000082P01AtanH0_exact q11EdgeS005G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01AtanDown = N3.frac (43233344899) (549755813888) := by simp only [q11EdgeS005G000082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P01AtanUp = N3.frac (86466689799) (1099511627776) := by simp only [q11EdgeS005G000082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P01AtanH0 = N3.frac (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d35501d4def5993f
  have hBridge7 : q11EdgeS005G000082P01AtanP6 = N3.frac (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a26ee56e9ff4f456
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (43233344899 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43233344899 : Int) * (8719842760035177692737535873992499436996422903616639588870866569861316008452075232875430014438158204151283237168833648397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (376987969509648930562872935923703132298729672021321213821031736387823353591438567655199209317141443346398881765957401414703999476903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) = N3.frac (376987969509648930562872935923703132298729672021321213821031736387823353591438567655199209317141443346398881765957401414703999476903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43233344899 : Int) * (42640869366349399983762034984601175690310583654702912485348436268076183395621113088467103682338824710444656068128535919416521201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) = N3.frac (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat)) = N3.frac (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((376987969509648930562872935923703132298729672021321213821031736387823353591438567655199209317141443346398881765957401414703999476903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) - ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat))) = N3.frac (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((376987969509648930562872935923703132298729672021321213821031736387823353591438567655199209317141443346398881765957401414703999476903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1843507412108587194039689058031366782580091875573762938858882229368058059950464548479981392714147343684957623444834234868044531921578703699 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1481189092579004678413653496811178992690135033542550573963825526889604467201580447732586658768462114615493248411923579837901373745896767866463195404059539051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) + ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat))) = N3.frac (1481189092579004678413653496811178992690135033542550573963825526889604467201580447732586658768462114615493248411923579837901373745896767866463195404059539051) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((86466689799 : Int) * 549755813888 - (43233344899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P01AtanUp - q11EdgeS005G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1481189092579004678413653496811178992690135033542550573963825526889604467201580447732586658768462114615493248411923579837901373745896767866463195404059539051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) + ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P01AtanUp - q11EdgeS005G000082P01AtanDown)) = N3.frac (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P01AtanSeries.lo = N3.frac (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5933db03d475cf83
  have hBridge52 : q11EdgeS005G000082P01AtanSeries.hi = N3.frac (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94615e01895db7a6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) - ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat))) = q11EdgeS005G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanH0) + ((q11EdgeS005G000082P01AtanDown * q11EdgeS005G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P01AtanUp - q11EdgeS005G000082P01AtanDown)) = q11EdgeS005G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fdc51c7103129b4d : q11EdgeS005G000082P01AtanShifted.lo = N3.frac (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6e76f68ee6569fd : q11EdgeS005G000082P01AtanShifted.hi = N3.frac (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanShifted_exact : atanS q11EdgeS005G000082P01AtanReduced = q11EdgeS005G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P01AtanReduced q11EdgeS005G000082P01AtanRatio q11EdgeS005G000082P01AtanIndex q11EdgeS005G000082P01AtanSeries q11EdgeS005G000082P01AtanShifted
    q11EdgeS005G000082P01AtanIndex_exact q11EdgeS005G000082P01AtanRatio_exact q11EdgeS005G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P01AtanSeries.lo = N3.frac (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5933db03d475cf83
  have hBridge9 : q11EdgeS005G000082P01AtanSeries.hi = N3.frac (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94615e01895db7a6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1481189092578991902907287584301924297644962876170747293927127800712438175147730927090231202049141148344441739370831843081570901044649132317856978863642904981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P01AtanSeries.lo) = N3.frac (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1481189092596170103639359535637178021891310958376833484527344035860606752998250964086973419310249124919752891458907760027398903204920871145817875678915720811 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P01AtanSeries.hi) = N3.frac (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P01AtanShifted.lo = N3.frac (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdc51c7103129b4d
  have hBridge21 : q11EdgeS005G000082P01AtanShifted.hi = N3.frac (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e76f68ee6569fd
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P01AtanSeries.lo) = q11EdgeS005G000082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P01AtanSeries.hi) = q11EdgeS005G000082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_673eb63d3318acd5 : q11EdgeS005G000082P01AtanPositive.lo = N3.frac (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1af5fd75090518a1 : q11EdgeS005G000082P01AtanPositive.hi = N3.frac (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P01AtanPositive_exact : atanP q11EdgeS005G000082P01AtanMagnitude = q11EdgeS005G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P01AtanMagnitude q11EdgeS005G000082P01AtanReduced q11EdgeS005G000082P01AtanShifted q11EdgeS005G000082P01AtanPositive
    q11EdgeS005G000082P01AtanReduced_exact q11EdgeS005G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01AtanMagnitude = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 245486950893750000000 < (278779288195738699543 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G000082P01AtanShifted.lo = N3.frac (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdc51c7103129b4d
  have hBridge24 : q11EdgeS005G000082P01AtanShifted.hi = N3.frac (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6e76f68ee6569fd
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1299511120776671297139880396925294254954285175833576521571949156520335207073638334965118454986923878125631663985048678509687338987205850405934288464694117336639626984135803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P01AtanShifted.hi) = N3.frac (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1299511120775033056254055665483163500178780555202123304190652916553793741401037472554071837320768426070952278279519949824407273587258964383082058268277756482123487048524677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P01AtanShifted.lo) = N3.frac (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G000082P01AtanPositive.lo = N3.frac (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_673eb63d3318acd5
  have hBridge46 : q11EdgeS005G000082P01AtanPositive.hi = N3.frac (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1af5fd75090518a1
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G000082P01AtanShifted.hi) = q11EdgeS005G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G000082P01AtanShifted.lo) = q11EdgeS005G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G000082P01AtanValue_exact : atanI q11EdgeS005G000082P01AtanArgument = q11EdgeS005G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P01AtanArgument q11EdgeS005G000082P01AtanMagnitude q11EdgeS005G000082P01AtanPositive q11EdgeS005G000082P01AtanValue
    q11EdgeS005G000082P01AtanMagnitude_exact q11EdgeS005G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01AtanArgument = N3.frac (278779288195738699543) (245486950893750000000) := by simp only [q11EdgeS005G000082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (245486950893750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 245486950893750000000 ≤ (278779288195738699543 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P01AtanPositive.lo = N3.frac (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_673eb63d3318acd5
  have hBridge10 : q11EdgeS005G000082P01AtanPositive.hi = N3.frac (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1af5fd75090518a1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (933282774646 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 930561894042744602334853356641180662939272654275125889345127925504823352214570252027722456617234528469785519872101547431145914192896400344270371796377897478395831204708352 rfl
  have hInt13 : (1527804916633057332007210500030931142620108478210848107076461772028568254130548878488080513238160027085144315751017373054061344540593477646690683700664152212125622006604677 : Int) * 1099511627776 < ((933282774646 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 869363398104248934466222447724043992964031068430072516932641357648134983467174930158763155062701418293662852766154597571419897832364922044489192720998102521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P01AtanPositive.lo) = N3.frac (933282774646) 1099511627776 := root129_rdn_cert (933282774646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((933282774648 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 931901514853291636927677748886037977162332397972187164586239490351621338252513030051653417206496085019022880444468515860053385105262553911435491323445946286329696782123007 rfl
  have hInt17 : (1527804916634695572902034857933796865079618477864127447737274530608635711834538587314891922582724205050756129514945781473158651803731644394555742957206819678585559764802683 : Int) * 1099511627776 ≤ (933282774648 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 868023777293701899873398055479186678740971324733011241691529792801336997429232152134832194473439861744425492193787629142512426919998768477324073193930053713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS005G000082P01AtanPositive.hi) = N3.frac (933282774648) 1099511627776 := root129_rup_cert (933282774648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P01AtanValue.lo = N3.frac (466641387323) (549755813888) := by simp only [q11EdgeS005G000082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P01AtanValue.hi = N3.frac (116660346831) (137438953472) := by simp only [q11EdgeS005G000082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (933282774646 : Int) * 549755813888 = (466641387323 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P01AtanPositive.lo) = q11EdgeS005G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (933282774648 : Int) * 137438953472 = (116660346831 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P01AtanPositive.hi) = q11EdgeS005G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P01 : EV := ⟨⟨((303710317937 : Rat) / 1099511627776), ((2372736859 : Rat) / 8589934592)⟩, ⟨((33001934059 : Rat) / 68719476736), ((264015472477 : Rat) / 549755813888)⟩, ⟨((466641387323 : Rat) / 549755813888), ((116660346831 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G000082P01AtU_exact : edge q11EdgeS005G000082P01U q11EdgeS005G000082Y = q11EdgeS005G000082P01 := by
  refine q11Edge082_exact q11EdgeS005G000082P01U q11EdgeS005G000082Y q11EdgeS005G000082P01LogArgument q11EdgeS005G000082P01AtanArgument q11EdgeS005G000082P01LogValue q11EdgeS005G000082P01AtanValue q11EdgeS005G000082P01
    q11EdgeS005G000082P01LogArgument_exact q11EdgeS005G000082P01AtanArgument_exact q11EdgeS005G000082P01LogValue_exact q11EdgeS005G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P01U = N3.frac (278779288195738699543) (229797147380543222500) := by simp only [q11EdgeS005G000082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 229797147380543222500 ≤ (278779288195738699543 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P01LogValue.lo = N3.frac (33001934059) (34359738368) := by simp only [q11EdgeS005G000082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P01LogValue.hi = N3.frac (264015472477) (274877906944) := by simp only [q11EdgeS005G000082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (33001934059 : Int) * (68719476736 : Int) = (33001934059 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) = N3.frac (33001934059) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (264015472477 : Int) * (549755813888 : Int) = (264015472477 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) = N3.frac (264015472477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P01AtanValue.lo = N3.frac (466641387323) (549755813888) := by simp only [q11EdgeS005G000082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P01AtanValue.hi = N3.frac (116660346831) (137438953472) := by simp only [q11EdgeS005G000082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((33001934059 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-35717542677 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-35717542677) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15791539723416403317631221760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (278779288195738699543 : Int) * (-35717542677 : Int) * (15791539723416403317631221760000 : Int) = (-9957311123594979330467582896611 : Int) * 229797147380543222500 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-9957311123594979330467582896611) (15791539723416403317631221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (466641387323 : Int) * (1579153972341640331763122176 : Int) = (1431929641684408434624140625 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.lo) = N3.frac (1431929641684408434624140625) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15791539723416403317631221760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15791539723416403317631221760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9957311123594979330467582896611 : Int) * 1579153972341640331763122176 + (1431929641684408434624140625 : Int) * 15791539723416403317631221760000) * (15791539723416403317631221760000 : Int) = (4361985293249105015773823353389 : Int) * 15791539723416403317631221760000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.lo)) = N3.frac (4361985293249105015773823353389) (15791539723416403317631221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((264015472477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-285740341411 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-285740341411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229797147380543222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (278779288195738699543 : Int) * (-285740341411 : Int) * (126332317787331226541049774080000 : Int) = (-79658488987365938202761969675173 : Int) * 229797147380543222500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-79658488987365938202761969675173) (126332317787331226541049774080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (116660346831 : Int) * (394788493085410082940780544 : Int) = (357982410421869255377578125 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.hi) = N3.frac (357982410421869255377578125) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (126332317787331226541049774080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-79658488987365938202761969675173 : Int) * 394788493085410082940780544 + (357982410421869255377578125 : Int) * 126332317787331226541049774080000) * (126332317787331226541049774080000 : Int) = (34895882347632223518063030324827 : Int) * 126332317787331226541049774080000 * 394788493085410082940780544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.hi)) = N3.frac (34895882347632223518063030324827) (126332317787331226541049774080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15791539723416403317631221760000 : Nat) := by decide +kernel
  have hInt79 : (303710317937 : Int) * 15791539723416403317631221760000 ≤ (4361985293249105015773823353389 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4361985293249105015773823353389 : Int) * 1099511627776 < ((303710317937 : Int)+1) * 15791539723416403317631221760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.lo))) = N3.frac (303710317937) 1099511627776 := root129_rdn_cert (303710317937 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (126332317787331226541049774080000 : Nat) := by decide +kernel
  have hInt83 : ((303710317952 : Int)-1) * 126332317787331226541049774080000 < (34895882347632223518063030324827 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (34895882347632223518063030324827 : Int) * 1099511627776 ≤ (303710317952 : Int) * 126332317787331226541049774080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.hi))) = N3.frac (303710317952) 1099511627776 := root129_rup_cert (303710317952 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P01.g.lo = N3.frac (303710317937) (1099511627776) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (303710317937 : Int) * 1099511627776 = (303710317937 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.lo))) = q11EdgeS005G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P01.g.hi = N3.frac (2372736859) (8589934592) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (303710317952 : Int) * 8589934592 = (2372736859 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P01AtanValue.hi))) = q11EdgeS005G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P01.l.lo = N3.frac (33001934059) (68719476736) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (33001934059 : Int) * 68719476736 = (33001934059 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.lo) = q11EdgeS005G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P01.l.hi = N3.frac (264015472477) (549755813888) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (264015472477 : Int) * 549755813888 = (264015472477 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P01LogValue.hi) = q11EdgeS005G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P01.a.lo = N3.frac (466641387323) (549755813888) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (466641387323 : Int) * 549755813888 = (466641387323 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P01AtanValue.lo = q11EdgeS005G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P01.a.hi = N3.frac (116660346831) (137438953472) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (116660346831 : Int) * 137438953472 = (116660346831 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P01AtanValue.hi = q11EdgeS005G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P01_exact : edge (q11EdgeS005G000082X - pinnedEdge 1) q11EdgeS005G000082Y = q11EdgeS005G000082P01 := by
  rw [q11EdgeS005G000082P01U_exact]
  exact q11EdgeS005G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
