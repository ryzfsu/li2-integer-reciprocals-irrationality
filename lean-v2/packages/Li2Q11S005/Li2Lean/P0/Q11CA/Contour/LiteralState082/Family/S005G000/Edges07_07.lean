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

def q11EdgeS005G000082P07U : Rat := ((26607856915082820667 : Rat) / 57449286845135805625)
def q11EdgeS005G000082P07LogArgument : Rat := ((4474468240807922173376104990122882324889 : Rat) / 3300420559014693926636597449417781640625)
def q11EdgeS005G000082P07AtanArgument : Rat := ((26607856915082820667 : Rat) / 61371737723437500000)
theorem q11EdgeS005G000082P07U_exact : q11EdgeS005G000082X - pinnedEdge 7 = q11EdgeS005G000082P07U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (36 : Int) * 459594294761086445000) * (57449286845135805625 : Int) = (26607856915082820667 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 7) = N3.frac (26607856915082820667) (57449286845135805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P07U = N3.frac (26607856915082820667) (57449286845135805625) := by simp only [q11EdgeS005G000082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26607856915082820667 : Int) * 57449286845135805625 = (26607856915082820667 : Int) * 57449286845135805625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 7) = q11EdgeS005G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P07LogArgument_exact : q11EdgeS005G000082P07U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P07LogArgument := by
  have hBridge1 : q11EdgeS005G000082P07U = N3.frac (26607856915082820667) (57449286845135805625) := by simp only [q11EdgeS005G000082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26607856915082820667 : Int) * (26607856915082820667 : Int) * (3300420559014693926636597449417781640625 : Int) = (707978049613520678139288583872882324889 : Int) * 57449286845135805625 * 57449286845135805625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07U * q11EdgeS005G000082P07U) = N3.frac (707978049613520678139288583872882324889) (3300420559014693926636597449417781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07U ^ 2) = (q11EdgeS005G000082P07U * q11EdgeS005G000082P07U) := pow_two q11EdgeS005G000082P07U
  have hBridge8 : (q11EdgeS005G000082P07U ^ 2) = N3.frac (707978049613520678139288583872882324889) (3300420559014693926636597449417781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * (98194780357500000 : Int) * (8449076631077616452189689470509521 : Int) = (9642214889457667827806250000000000 : Int) * 91918858952217289 * 91918858952217289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G000082Y * q11EdgeS005G000082Y) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G000082Y ^ 2) = (q11EdgeS005G000082Y * q11EdgeS005G000082Y) := pow_two q11EdgeS005G000082Y
  have hBridge16 : (q11EdgeS005G000082Y ^ 2) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := hBridge15.trans hBridge14
  have hInt17 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((707978049613520678139288583872882324889 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 3300420559014693926636597449417781640625) * (3300420559014693926636597449417781640625 : Int) = (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P07U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P07LogArgument = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := by simp only [q11EdgeS005G000082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 = (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P07U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P07AtanArgument_exact : q11EdgeS005G000082P07U / q11EdgeS005G000082Y = q11EdgeS005G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P07U = N3.frac (26607856915082820667) (57449286845135805625) := by simp only [q11EdgeS005G000082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26607856915082820667 : Int) * 91918858952217289 * (61371737723437500000 : Int) = (26607856915082820667 : Int) * 57449286845135805625 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07U / q11EdgeS005G000082Y) = N3.frac (26607856915082820667) (61371737723437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P07AtanArgument = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26607856915082820667 : Int) * 61371737723437500000 = (26607856915082820667 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P07U / q11EdgeS005G000082Y) = q11EdgeS005G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P07LogK : Int := 1
def q11EdgeS005G000082P07LogDown : Rat := ((745318629991 : Rat) / 1099511627776)
def q11EdgeS005G000082P07LogUp : Rat := ((93164828749 : Rat) / 137438953472)
def q11EdgeS005G000082P07LogY : Rat := ((-354192997785 : Rat) / 1844830257767)
theorem q11EdgeS005G000082P07LogK_exact : logRed q11EdgeS005G000082P07LogArgument = q11EdgeS005G000082P07LogK := by
  have hBridge1 : q11EdgeS005G000082P07LogArgument = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := by simp only [q11EdgeS005G000082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3300420559014693926636597449417781640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1477029666353608207675647274402388730884 : Int) * 4474468240807922173376104990122882324889 + (-2002448540922726000045959041992020429395 : Int) * 3300420559014693926636597449417781640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P07LogArgument.num = (4474468240807922173376104990122882324889 : Int) ∧ q11EdgeS005G000082P07LogArgument.den = (3300420559014693926636597449417781640625 : Nat) := N3.canonical hInt2 (1477029666353608207675647274402388730884) (-2002448540922726000045959041992020429395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 4474468240807922173376104990122882324889 := by decide +kernel
  have hInt6 : (4474468240807922173376104990122882324889 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4474468240807922173376104990122882324889 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 3300420559014693926636597449417781640625 := by decide +kernel
  have hInt9 : (3300420559014693926636597449417781640625 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3300420559014693926636597449417781640625 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4474468240807922173376104990122882324889 : Int) * 1 * (3300420559014693926636597449417781640625 : Int) = (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P07LogArgument / pow2z (0 : Int)) = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3300420559014693926636597449417781640625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3300420559014693926636597449417781640625 < (4474468240807922173376104990122882324889 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G000082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (131 : Int) - 131 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4474468240807922173376104990122882324889 : Int) - (Nat.log2 3300420559014693926636597449417781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G000082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G000082P07LogDown_exact : rdn (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK) = q11EdgeS005G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogArgument = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := by simp only [q11EdgeS005G000082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6600841118029387853273194898835563281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4474468240807922173376104990122882324889 : Int) * 1 * (6600841118029387853273194898835563281250 : Int) = (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK) = N3.frac (4474468240807922173376104990122882324889) (6600841118029387853273194898835563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6600841118029387853273194898835563281250 : Nat) := by decide +kernel
  have hInt17 : (745318629991 : Int) * 6600841118029387853273194898835563281250 ≤ (4474468240807922173376104990122882324889 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4474468240807922173376104990122882324889 : Int) * 1099511627776 < ((745318629991 : Int)+1) * 6600841118029387853273194898835563281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK)) = N3.frac (745318629991) 1099511627776 := root129_rdn_cert (745318629991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P07LogDown = N3.frac (745318629991) (1099511627776) := by simp only [q11EdgeS005G000082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (745318629991 : Int) * 1099511627776 = (745318629991 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK)) = q11EdgeS005G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P07LogUp_exact : rup (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK) = q11EdgeS005G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogArgument = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := by simp only [q11EdgeS005G000082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3300420559014693926636597449417781640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6600841118029387853273194898835563281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4474468240807922173376104990122882324889 : Int) * 1 * (6600841118029387853273194898835563281250 : Int) = (4474468240807922173376104990122882324889 : Int) * 3300420559014693926636597449417781640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK) = N3.frac (4474468240807922173376104990122882324889) (6600841118029387853273194898835563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6600841118029387853273194898835563281250 : Nat) := by decide +kernel
  have hInt17 : ((745318629992 : Int)-1) * 6600841118029387853273194898835563281250 < (4474468240807922173376104990122882324889 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4474468240807922173376104990122882324889 : Int) * 1099511627776 ≤ (745318629992 : Int) * 6600841118029387853273194898835563281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK)) = N3.frac (745318629992) 1099511627776 := root129_rup_cert (745318629992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P07LogUp = N3.frac (93164828749) (137438953472) := by simp only [q11EdgeS005G000082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (745318629992 : Int) * 137438953472 = (93164828749 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P07LogArgument / pow2z q11EdgeS005G000082P07LogK)) = q11EdgeS005G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P07LogY_exact : logCoordinate q11EdgeS005G000082P07LogDown = q11EdgeS005G000082P07LogY := by
  have hBridge1 : q11EdgeS005G000082P07LogDown = N3.frac (745318629991) (1099511627776) := by simp only [q11EdgeS005G000082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((745318629991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-354192997785 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P07LogDown - (1 : Rat)) = N3.frac (-354192997785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((745318629991 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1844830257767 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P07LogDown + (1 : Rat)) = N3.frac (1844830257767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-354192997785 : Int) * 1099511627776 * (1844830257767 : Int) = (-354192997785 : Int) * 1099511627776 * (1844830257767 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P07LogDown - (1 : Rat)) / (q11EdgeS005G000082P07LogDown + (1 : Rat))) = N3.frac (-354192997785) (1844830257767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P07LogDown = ((q11EdgeS005G000082P07LogDown - (1 : Rat)) / (q11EdgeS005G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P07LogDown = N3.frac (-354192997785) (1844830257767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-354192997785 : Int) * 1844830257767 = (-354192997785 : Int) * 1844830257767 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P07LogDown = q11EdgeS005G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P07LogH0 : Rat := ((462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524 : Rat) / 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449)
def q11EdgeS005G000082P07LogH1 : Rat := ((137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281 : Rat) / 402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323)
def q11EdgeS005G000082P07LogH2 : Rat := ((40490591993311975648905611575575118940138872179566910987942124373816318944 : Rat) / 197109920405853071286446257750323625572748666809794600928407919482750877845)
def q11EdgeS005G000082P07LogH3 : Rat := ((1703603167134835514471770251318402377706095159603 : Rat) / 11583122574839615044722579176517820919931967511521)
def q11EdgeS005G000082P07LogH4 : Rat := ((3506041781528957948749564 : Rat) / 30630588119753900974436601)
def q11EdgeS005G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P07LogP1 : Rat := ((125452679679925014906225 : Rat) / 3403398679972655663826289)
def q11EdgeS005G000082P07LogP2 : Rat := ((15738374838873870740499745948780288445543750625 : Rat) / 11583122574839615044722579176517820919931967511521)
def q11EdgeS005G000082P07LogP3 : Rat := ((1974421297343835174416479973920837610916472304307964152878519160140625 : Rat) / 39421984081170614257289251550064725114549733361958920185681583896550175569)
def q11EdgeS005G000082P07LogP4 : Rat := ((247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625 : Rat) / 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441)
def q11EdgeS005G000082P07LogP5 : Rat := ((31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625 : Rat) / 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449)
def q11EdgeS005G000082P07LogP6 : Rat := ((3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625 : Rat) / 1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761)
theorem q11EdgeS005G000082P07LogH6_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 6 0 = q11EdgeS005G000082P07LogH6 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P07LogH5_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 5 1 = q11EdgeS005G000082P07LogH5 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3403398679972655663826289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH6)) = q11EdgeS005G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 5 0 q11EdgeS005G000082P07LogH6 q11EdgeS005G000082P07LogH5 q11EdgeS005G000082P07LogH6_exact hBridge32
theorem q11EdgeS005G000082P07LogH4_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 4 2 = q11EdgeS005G000082P07LogH4 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH4 = N3.frac (3506041781528957948749564) (30630588119753900974436601) := by simp only [q11EdgeS005G000082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (1 : Int) * (3403398679972655663826289 : Int) = (11404789061811364991475 : Int) * 3403398679972655663826289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH5) = N3.frac (11404789061811364991475) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30630588119753900974436601 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3403398679972655663826289 + (11404789061811364991475 : Int) * 9) * (30630588119753900974436601 : Int) = (3506041781528957948749564 : Int) * 9 * 3403398679972655663826289 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH5)) = N3.frac (3506041781528957948749564) (30630588119753900974436601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30630588119753900974436601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30630588119753900974436601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3506041781528957948749564 : Int) * 30630588119753900974436601 = (3506041781528957948749564 : Int) * 30630588119753900974436601 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH5)) = q11EdgeS005G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 4 1 q11EdgeS005G000082P07LogH5 q11EdgeS005G000082P07LogH4 q11EdgeS005G000082P07LogH5_exact hBridge32
theorem q11EdgeS005G000082P07LogH3_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 3 3 = q11EdgeS005G000082P07LogH3 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH3 = N3.frac (1703603167134835514471770251318402377706095159603) (11583122574839615044722579176517820919931967511521) := by simp only [q11EdgeS005G000082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH4 = N3.frac (3506041781528957948749564) (30630588119753900974436601) := by simp only [q11EdgeS005G000082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30630588119753900974436601 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (3506041781528957948749564 : Int) * (11583122574839615044722579176517820919931967511521 : Int) = (48871370729176222368544654672999389144385515100 : Int) * 3403398679972655663826289 * 30630588119753900974436601 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH4) = N3.frac (48871370729176222368544654672999389144385515100) (11583122574839615044722579176517820919931967511521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11583122574839615044722579176517820919931967511521 + (48871370729176222368544654672999389144385515100 : Int) * 7) * (11583122574839615044722579176517820919931967511521 : Int) = (1703603167134835514471770251318402377706095159603 : Int) * 7 * 11583122574839615044722579176517820919931967511521 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH4)) = N3.frac (1703603167134835514471770251318402377706095159603) (11583122574839615044722579176517820919931967511521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1703603167134835514471770251318402377706095159603 : Int) * 11583122574839615044722579176517820919931967511521 = (1703603167134835514471770251318402377706095159603 : Int) * 11583122574839615044722579176517820919931967511521 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH4)) = q11EdgeS005G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 3 2 q11EdgeS005G000082P07LogH4 q11EdgeS005G000082P07LogH3 q11EdgeS005G000082P07LogH4_exact hBridge32
theorem q11EdgeS005G000082P07LogH2_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 2 4 = q11EdgeS005G000082P07LogH2 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH2 = N3.frac (40490591993311975648905611575575118940138872179566910987942124373816318944) (197109920405853071286446257750323625572748666809794600928407919482750877845) := by simp only [q11EdgeS005G000082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH3 = N3.frac (1703603167134835514471770251318402377706095159603) (11583122574839615044722579176517820919931967511521) := by simp only [q11EdgeS005G000082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (1703603167134835514471770251318402377706095159603 : Int) * (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) = (213721582428272278323272005102078765117827763521598160452108095453228675 : Int) * 3403398679972655663826289 * 11583122574839615044722579176517820919931967511521 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH3) = N3.frac (213721582428272278323272005102078765117827763521598160452108095453228675) (39421984081170614257289251550064725114549733361958920185681583896550175569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (197109920405853071286446257750323625572748666809794600928407919482750877845 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39421984081170614257289251550064725114549733361958920185681583896550175569 + (213721582428272278323272005102078765117827763521598160452108095453228675 : Int) * 5) * (197109920405853071286446257750323625572748666809794600928407919482750877845 : Int) = (40490591993311975648905611575575118940138872179566910987942124373816318944 : Int) * 5 * 39421984081170614257289251550064725114549733361958920185681583896550175569 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH3)) = N3.frac (40490591993311975648905611575575118940138872179566910987942124373816318944) (197109920405853071286446257750323625572748666809794600928407919482750877845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197109920405853071286446257750323625572748666809794600928407919482750877845 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (197109920405853071286446257750323625572748666809794600928407919482750877845 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40490591993311975648905611575575118940138872179566910987942124373816318944 : Int) * 197109920405853071286446257750323625572748666809794600928407919482750877845 = (40490591993311975648905611575575118940138872179566910987942124373816318944 : Int) * 197109920405853071286446257750323625572748666809794600928407919482750877845 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH3)) = q11EdgeS005G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 2 3 q11EdgeS005G000082P07LogH3 q11EdgeS005G000082P07LogH2 q11EdgeS005G000082P07LogH3_exact hBridge32
theorem q11EdgeS005G000082P07LogH1_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 1 5 = q11EdgeS005G000082P07LogH1 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH1 = N3.frac (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281) (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323) := by simp only [q11EdgeS005G000082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH2 = N3.frac (40490591993311975648905611575575118940138872179566910987942124373816318944) (197109920405853071286446257750323625572748666809794600928407919482750877845) := by simp only [q11EdgeS005G000082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (197109920405853071286446257750323625572748666809794600928407919482750877845 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (40490591993311975648905611575575118940138872179566910987942124373816318944 : Int) * (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) = (1015930653477500758510498413775652360883004960093277606671093621597556264309580905617871770205280 : Int) * 3403398679972655663826289 * 197109920405853071286446257750323625572748666809794600928407919482750877845 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH2) = N3.frac (1015930653477500758510498413775652360883004960093277606671093621597556264309580905617871770205280) (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 + (1015930653477500758510498413775652360883004960093277606671093621597556264309580905617871770205280 : Int) * 3) * (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 : Int) = (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281 : Int) * 3 * 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH2)) = N3.frac (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281) (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281 : Int) * 402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 = (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281 : Int) * 402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH2)) = q11EdgeS005G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 1 4 q11EdgeS005G000082P07LogH2 q11EdgeS005G000082P07LogH1 q11EdgeS005G000082P07LogH2_exact hBridge32
theorem q11EdgeS005G000082P07LogH0_exact : hsum (q11EdgeS005G000082P07LogY ^ 2) 0 6 = q11EdgeS005G000082P07LogH0 := by
  have hBridge1 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge8 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P07LogH0 = N3.frac (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := by simp only [q11EdgeS005G000082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P07LogH1 = N3.frac (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281) (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323) := by simp only [q11EdgeS005G000082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125452679679925014906225 : Int) * (137216520544191615708228701518703260135248962357429604132053975334827087274777200774982260578349281 : Int) * (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) = (5738060066208106952108528736490919776832191700933784644234142828072293377748728255342729338808533281655960357809837058075 : Int) * 3403398679972655663826289 * 402506185751277340298091618832128909157799842431449313936122083410103255445545374174385935803200323 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH1) = N3.frac (5738060066208106952108528736490919776832191700933784644234142828072293377748728255342729338808533281655960357809837058075) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 + (5738060066208106952108528736490919776832191700933784644234142828072293377748728255342729338808533281655960357809837058075 : Int) * 1) * (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) = (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524 : Int) * 1 * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH1)) = N3.frac (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 = (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P07LogY ^ 2) * q11EdgeS005G000082P07LogH1)) = q11EdgeS005G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 0 5 q11EdgeS005G000082P07LogH1 q11EdgeS005G000082P07LogH0 q11EdgeS005G000082P07LogH1_exact hBridge32
theorem q11EdgeS005G000082P07LogP0_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P07LogP0 := by
  have hBridge1 : q11EdgeS005G000082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P07LogP1_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P07LogP1 := by
  have hBridge1 : q11EdgeS005G000082P07LogP1 = N3.frac (125452679679925014906225) (3403398679972655663826289) := by simp only [q11EdgeS005G000082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (125452679679925014906225 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP0 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125452679679925014906225 : Int) * 3403398679972655663826289 = (125452679679925014906225 : Int) * 3403398679972655663826289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP0 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 0 q11EdgeS005G000082P07LogP0 q11EdgeS005G000082P07LogP1 q11EdgeS005G000082P07LogP0_exact hBridge19
theorem q11EdgeS005G000082P07LogP2_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P07LogP2 := by
  have hBridge1 : q11EdgeS005G000082P07LogP2 = N3.frac (15738374838873870740499745948780288445543750625) (11583122574839615044722579176517820919931967511521) := by simp only [q11EdgeS005G000082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP1 = N3.frac (125452679679925014906225) (3403398679972655663826289) := by simp only [q11EdgeS005G000082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125452679679925014906225 : Int) * (125452679679925014906225 : Int) * (11583122574839615044722579176517820919931967511521 : Int) = (15738374838873870740499745948780288445543750625 : Int) * 3403398679972655663826289 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP1 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (15738374838873870740499745948780288445543750625) (11583122574839615044722579176517820919931967511521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15738374838873870740499745948780288445543750625 : Int) * 11583122574839615044722579176517820919931967511521 = (15738374838873870740499745948780288445543750625 : Int) * 11583122574839615044722579176517820919931967511521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP1 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 1 q11EdgeS005G000082P07LogP1 q11EdgeS005G000082P07LogP2 q11EdgeS005G000082P07LogP1_exact hBridge19
theorem q11EdgeS005G000082P07LogP3_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P07LogP3 := by
  have hBridge1 : q11EdgeS005G000082P07LogP3 = N3.frac (1974421297343835174416479973920837610916472304307964152878519160140625) (39421984081170614257289251550064725114549733361958920185681583896550175569) := by simp only [q11EdgeS005G000082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP2 = N3.frac (15738374838873870740499745948780288445543750625) (11583122574839615044722579176517820919931967511521) := by simp only [q11EdgeS005G000082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (11583122574839615044722579176517820919931967511521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15738374838873870740499745948780288445543750625 : Int) * (125452679679925014906225 : Int) * (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) = (1974421297343835174416479973920837610916472304307964152878519160140625 : Int) * 11583122574839615044722579176517820919931967511521 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP2 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (1974421297343835174416479973920837610916472304307964152878519160140625) (39421984081170614257289251550064725114549733361958920185681583896550175569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1974421297343835174416479973920837610916472304307964152878519160140625 : Int) * 39421984081170614257289251550064725114549733361958920185681583896550175569 = (1974421297343835174416479973920837610916472304307964152878519160140625 : Int) * 39421984081170614257289251550064725114549733361958920185681583896550175569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP2 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 2 q11EdgeS005G000082P07LogP2 q11EdgeS005G000082P07LogP3 q11EdgeS005G000082P07LogP2_exact hBridge19
theorem q11EdgeS005G000082P07LogP4_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P07LogP4 := by
  have hBridge1 : q11EdgeS005G000082P07LogP4 = N3.frac (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625) (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441) := by simp only [q11EdgeS005G000082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP3 = N3.frac (1974421297343835174416479973920837610916472304307964152878519160140625) (39421984081170614257289251550064725114549733361958920185681583896550175569) := by simp only [q11EdgeS005G000082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (39421984081170614257289251550064725114549733361958920185681583896550175569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1974421297343835174416479973920837610916472304307964152878519160140625 : Int) * (125452679679925014906225 : Int) * (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) = (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625 : Int) * 39421984081170614257289251550064725114549733361958920185681583896550175569 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP3 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625) (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625 : Int) * 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 = (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625 : Int) * 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP3 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 3 q11EdgeS005G000082P07LogP3 q11EdgeS005G000082P07LogP4 q11EdgeS005G000082P07LogP3_exact hBridge19
theorem q11EdgeS005G000082P07LogP5_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P07LogP5 := by
  have hBridge1 : q11EdgeS005G000082P07LogP5 = N3.frac (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := by simp only [q11EdgeS005G000082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP4 = N3.frac (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625) (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441) := by simp only [q11EdgeS005G000082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247696442568898136792654908442453831247850807665257392304560691121381517684593720992187890625 : Int) * (125452679679925014906225 : Int) * (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) = (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625 : Int) * 134168728583759113432697206277376303052599947477149771312040694470034418481848458058128645267733441 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP4 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 = (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP4 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 4 q11EdgeS005G000082P07LogP4 q11EdgeS005G000082P07LogP5 q11EdgeS005G000082P07LogP4_exact hBridge19
theorem q11EdgeS005G000082P07LogP6_exact : (q11EdgeS005G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P07LogP6 := by
  have hBridge1 : q11EdgeS005G000082P07LogP6 = N3.frac (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625) (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761) := by simp only [q11EdgeS005G000082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P07LogP5 = N3.frac (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := by simp only [q11EdgeS005G000082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge10 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge9.trans hBridge8
  have hInt11 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31074182467452920744623996076925068198684630622731596183456160571998626090373675747561108143911624604979064931640625 : Int) * (125452679679925014906225 : Int) * (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 : Int) = (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625 : Int) * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 * 3403398679972655663826289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P07LogP5 * (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625) (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625 : Int) * 1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 = (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625 : Int) * 1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P07LogP5 * (q11EdgeS005G000082P07LogY ^ 2)) = q11EdgeS005G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07LogY ^ 2) 5 q11EdgeS005G000082P07LogP5 q11EdgeS005G000082P07LogP6 q11EdgeS005G000082P07LogP5_exact hBridge19
def q11EdgeS005G000082P07LogPositive : QI := ⟨((83655685899 : Rat) / 274877906944), ((167311372899 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P07LogPositive_exact : logPos q11EdgeS005G000082P07LogArgument q11EdgeS005G000082P07LogK = q11EdgeS005G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P07LogArgument q11EdgeS005G000082P07LogK q11EdgeS005G000082P07LogDown q11EdgeS005G000082P07LogUp q11EdgeS005G000082P07LogY q11EdgeS005G000082P07LogH0 q11EdgeS005G000082P07LogP6 q11EdgeS005G000082P07LogPositive
    q11EdgeS005G000082P07LogDown_exact q11EdgeS005G000082P07LogUp_exact q11EdgeS005G000082P07LogY_exact q11EdgeS005G000082P07LogH0_exact q11EdgeS005G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07LogDown = N3.frac (745318629991) (1099511627776) := by simp only [q11EdgeS005G000082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P07LogUp = N3.frac (93164828749) (137438953472) := by simp only [q11EdgeS005G000082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P07LogY = N3.frac (-354192997785) (1844830257767) := by simp only [q11EdgeS005G000082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P07LogH0 = N3.frac (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524) (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449) := by simp only [q11EdgeS005G000082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P07LogP6 = N3.frac (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625) (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761) := by simp only [q11EdgeS005G000082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (745318629991 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1844830257767 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-354192997785 : Int) * 1 < (0 : Int) * 1844830257767 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G000082P07LogY) = N3.frac (354192997785) (1844830257767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-354192997785) (1844830257767))
  have hInt18 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-354192997785 : Int) * (462367733821783388228526772068821978301113672283977212872967585348387967273791510222796700906077018267752542090566417288524 : Int) * (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) = (-163767413721394393211576378053185462827965672990311956850105481443678377745926688868894836740531444824349480677612110308069566837919340 : Int) * 1844830257767 * 456629673755575281276418243332331058524281480583043428228733442520315673896042781967453971567268484986096581732756580230449 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0) = N3.frac (-163767413721394393211576378053185462827965672990311956850105481443678377745926688868894836740531444824349480677612110308069566837919340) (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-163767413721394393211576378053185462827965672990311956850105481443678377745926688868894836740531444824349480677612110308069566837919340 : Int) * (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) = (-327534827442788786423152756106370925655931345980623913700210962887356755491853377737789673481062889648698961355224220616139133675838680 : Int) * 1 * 842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) = N3.frac (-327534827442788786423152756106370925655931345980623913700210962887356755491853377737789673481062889648698961355224220616139133675838680) (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2867037474126181788987452808632512391211116994324865242270848228210579908939918900412952662705666823453692866719030745092232239941643299692696943881919057951687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (354192997785 : Int) * (3898339459404913191169437843732623946918794104500139225259339462175117324011646700446410409503262070875131036608715472484189113769775390625 : Int) * (2867037474126181788987452808632512391211116994324865242270848228210579908939918900412952662705666823453692866719030745092232239941643299692696943881919057951687 : Int) = (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 1844830257767 * 1554092828896069319630726134862902698896525429369749456545394460667858808653348747724834270864150802845862691711183301862852440961908766804724473761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) = N3.frac (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625) (2867037474126181788987452808632512391211116994324865242270848228210579908939918900412952662705666823453692866719030745092232239941643299692696943881919057951687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1844830257767 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-354192997785 : Int) * (-354192997785 : Int) * (3403398679972655663826289 : Int) = (125452679679925014906225 : Int) * 1844830257767 * 1844830257767 := by decide +kernel
  have hBridge37 : (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) = N3.frac (125452679679925014906225) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G000082P07LogY ^ 2) = (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogY) := pow_two q11EdgeS005G000082P07LogY
  have hBridge39 : (q11EdgeS005G000082P07LogY ^ 2) = N3.frac (125452679679925014906225) (3403398679972655663826289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3403398679972655663826289 - (125452679679925014906225 : Int) * 1) * (3403398679972655663826289 : Int) = (3277946000292730648920064 : Int) * 1 * 3403398679972655663826289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2)) = N3.frac (3277946000292730648920064) (3403398679972655663826289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2867037474126181788987452808632512391211116994324865242270848228210579908939918900412952662705666823453692866719030745092232239941643299692696943881919057951687 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3403398679972655663826289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2761355605002702259590027928990984525773994893118033434177915106372702206648620655509800211002478603523822973061893961230099104757630575212146189091945433792512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3277946000292730648920064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 3403398679972655663826289 * (2761355605002702259590027928990984525773994893118033434177915106372702206648620655509800211002478603523822973061893961230099104757630575212146189091945433792512 : Int) = (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 2867037474126181788987452808632512391211116994324865242270848228210579908939918900412952662705666823453692866719030745092232239941643299692696943881919057951687 * (3277946000292730648920064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))) = N3.frac (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625) (2761355605002702259590027928990984525773994893118033434177915106372702206648620655509800211002478603523822973061893961230099104757630575212146189091945433792512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2761355605002702259590027928990984525773994893118033434177915106372702206648620655509800211002478603523822973061893961230099104757630575212146189091945433792512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) = (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 1 * 2761355605002702259590027928990984525773994893118033434177915106372702206648620655509800211002478603523822973061893961230099104757630575212146189091945433792512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2)))) = N3.frac (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625) (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((93164828749 : Int) * 1099511627776 - (745318629991 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (745318629991 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (745318629991 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (745318629991 : Int) = (1 : Int) * 1099511627776 * (745318629991 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) / q11EdgeS005G000082P07LogDown) = N3.frac (1) (745318629991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-327534827442788786423152756106370925655931345980623913700210962887356755491853377737789673481062889648698961355224220616139133675838680 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 - (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383) * (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) = (-536820740167094146451120831398473620124780983374083849186624259425890398514199224396961063535210353790967765187654099705122070328673164684646325244683874403385 : Int) * 842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) = N3.frac (-536820740167094146451120831398473620124780983374083849186624259425890398514199224396961063535210353790967765187654099705122070328673164684646325244683874403385) (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-536820740167094146451120831398473620124780983374083849186624259425890398514199224396961063535210353790967765187654099705122070328673164684646325244683874403385 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) * (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Int) = (200363247822961041776137233298219960565769301805252353075037963536539445818827489635159473203431309339183615595299884428335059866657622448890335907079190637615483785531144051 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogK : Rat) * L2.lo)) = N3.frac (200363247822961041776137233298219960565769301805252353075037963536539445818827489635159473203431309339183615595299884428335059866657622448890335907079190637615483785531144051) (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-327534827442788786423152756106370925655931345980623913700210962887356755491853377737789673481062889648698961355224220616139133675838680 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 + (1380764539510182515337993979744884449763246397830088871144472838176754421625772307085418000684389845619749800261135513257287623220979167931588134765625 : Int) * 842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383) * (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) = (-536820737405565067430755800722485660635012083847591053526446517136944722160690381145416449364374352422188073948154499182851043814097918242687989381507604872135 : Int) * 842404238738559061110548196625285635742330166452480413148569681000687242807846918618277889771151808136996126289198905414004644932147383 * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) = N3.frac (-536820737405565067430755800722485660635012083847591053526446517136944722160690381145416449364374352422188073948154499182851043814097918242687989381507604872135) (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (745318629991 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-536820737405565067430755800722485660635012083847591053526446517136944722160690381145416449364374352422188073948154499182851043814097918242687989381507604872135 : Int) * 745318629991 + (1 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) * (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) = (-536820737403712600919194130342128914423101745609039052631599725604117240474123927763587783135822735375451695098772270677204556704060338830015648825200667851719 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 * 745318629991 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) / q11EdgeS005G000082P07LogDown)) = N3.frac (-536820737403712600919194130342128914423101745609039052631599725604117240474123927763587783135822735375451695098772270677204556704060338830015648825200667851719) (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-536820737403712600919194130342128914423101745609039052631599725604117240474123927763587783135822735375451695098772270677204556704060338830015648825200667851719 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256) * (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Int) = (200363249140644044979198994610154458795499074244036136424032948768097375218873005738217158818356659882811817172669130114713264742195386442747588968307953187622385094804850829 : Int) * 1380677802501351129795013964495492262886997446559016717088957553186351103324310327754900105501239301761911486530946980615049552378815287606073094545972716896256 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) / q11EdgeS005G000082P07LogDown)) + ((q11EdgeS005G000082P07LogK : Rat) * L2.hi)) = N3.frac (200363249140644044979198994610154458795499074244036136424032948768097375218873005738217158818356659882811817172669130114713264742195386442747588968307953187622385094804850829) (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (334622743596 : Int) * 658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 ≤ (200363247822961041776137233298219960565769301805252353075037963536539445818827489635159473203431309339183615595299884428335059866657622448890335907079190637615483785531144051 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (200363247822961041776137233298219960565769301805252353075037963536539445818827489635159473203431309339183615595299884428335059866657622448890335907079190637615483785531144051 : Int) * 1099511627776 < ((334622743596 : Int)+1) * 658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogK : Rat) * L2.lo))) = N3.frac (334622743596) 1099511627776 := root129_rdn_cert (334622743596 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((334622745798 : Int)-1) * 658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 < (200363249140644044979198994610154458795499074244036136424032948768097375218873005738217158818356659882811817172669130114713264742195386442747588968307953187622385094804850829 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (200363249140644044979198994610154458795499074244036136424032948768097375218873005738217158818356659882811817172669130114713264742195386442747588968307953187622385094804850829 : Int) * 1099511627776 ≤ (334622745798 : Int) * 658358479738879742524630529639955645984171603469379766983488823502708007490306056859445622206325198059993499055360307986759926022918361475979373238550528000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) / q11EdgeS005G000082P07LogDown)) + ((q11EdgeS005G000082P07LogK : Rat) * L2.hi))) = N3.frac (334622745798) 1099511627776 := root129_rup_cert (334622745798 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G000082P07LogPositive.lo = N3.frac (83655685899) (274877906944) := by simp only [q11EdgeS005G000082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G000082P07LogPositive.hi = N3.frac (167311372899) (549755813888) := by simp only [q11EdgeS005G000082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (334622743596 : Int) * 274877906944 = (83655685899 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogK : Rat) * L2.lo))) = q11EdgeS005G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (334622745798 : Int) * 549755813888 = (167311372899 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G000082P07LogY * q11EdgeS005G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G000082P07LogY) * q11EdgeS005G000082P07LogP6) / ((1 : Rat) - (q11EdgeS005G000082P07LogY ^ 2))))) + ((q11EdgeS005G000082P07LogUp - q11EdgeS005G000082P07LogDown) / q11EdgeS005G000082P07LogDown)) + ((q11EdgeS005G000082P07LogK : Rat) * L2.hi))) = q11EdgeS005G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G000082P07LogValue : QI := ⟨((83655685899 : Rat) / 274877906944), ((167311372899 : Rat) / 549755813888)⟩
theorem q11EdgeS005G000082P07LogValue_exact : logI q11EdgeS005G000082P07LogArgument = q11EdgeS005G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P07LogArgument q11EdgeS005G000082P07LogK q11EdgeS005G000082P07LogPositive q11EdgeS005G000082P07LogValue q11EdgeS005G000082P07LogK_exact q11EdgeS005G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07LogArgument = N3.frac (4474468240807922173376104990122882324889) (3300420559014693926636597449417781640625) := by simp only [q11EdgeS005G000082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3300420559014693926636597449417781640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3300420559014693926636597449417781640625 < (4474468240807922173376104990122882324889 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P07LogPositive.lo = N3.frac (83655685899) (274877906944) := by simp only [q11EdgeS005G000082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P07LogPositive.hi = N3.frac (167311372899) (549755813888) := by simp only [q11EdgeS005G000082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P07LogValue.lo = N3.frac (83655685899) (274877906944) := by simp only [q11EdgeS005G000082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P07LogValue.hi = N3.frac (167311372899) (549755813888) := by simp only [q11EdgeS005G000082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (83655685899 : Int) * 274877906944 = (83655685899 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P07LogPositive.lo = q11EdgeS005G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (167311372899 : Int) * 549755813888 = (167311372899 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P07LogPositive.hi = q11EdgeS005G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P07AtanMagnitude : Rat := ((26607856915082820667 : Rat) / 61371737723437500000)
def q11EdgeS005G000082P07AtanReduced : Rat := ((26607856915082820667 : Rat) / 61371737723437500000)
def q11EdgeS005G000082P07AtanRatio : Rat := ((-8156023893271858666 : Rat) / 149351332361957820667)
def q11EdgeS005G000082P07AtanDown : Rat := ((-7505493059 : Rat) / 137438953472)
def q11EdgeS005G000082P07AtanUp : Rat := ((-60043944471 : Rat) / 1099511627776)
def q11EdgeS005G000082P07AtanIndex : Nat := 2
theorem q11EdgeS005G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P07AtanArgument = q11EdgeS005G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P07AtanArgument = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 61371737723437500000 ≤ (26607856915082820667 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P07AtanMagnitude = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26607856915082820667 : Int) * 61371737723437500000 = (26607856915082820667 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P07AtanArgument = q11EdgeS005G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P07AtanMagnitude = q11EdgeS005G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P07AtanMagnitude = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (26607856915082820667 : Int) * 1 ≤ (1 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P07AtanReduced = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26607856915082820667 : Int) * 61371737723437500000 = (26607856915082820667 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P07AtanMagnitude = q11EdgeS005G000082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P07AtanIndex_exact : atIdx q11EdgeS005G000082P07AtanReduced = q11EdgeS005G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P07AtanReduced = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 61371737723437500000 ≤ (26607856915082820667 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 61371737723437500000 ≤ (26607856915082820667 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (26607856915082820667 : Int) * 8 < (5 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge37 : q11EdgeS005G000082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G000082P07AtanIndex]
theorem q11EdgeS005G000082P07AtanRatio_exact : (q11EdgeS005G000082P07AtanReduced - (q11EdgeS005G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P07AtanReduced * ((q11EdgeS005G000082P07AtanIndex : Rat) / 4)) = q11EdgeS005G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P07AtanReduced = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G000082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G000082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26607856915082820667 : Int) * 2 - (1 : Int) * 61371737723437500000) * (61371737723437500000 : Int) = (-4078011946635929333 : Int) * 61371737723437500000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P07AtanReduced - ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4078011946635929333) (61371737723437500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (122743475446875000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26607856915082820667 : Int) * (1 : Int) * (122743475446875000000 : Int) = (26607856915082820667 : Int) * 61371737723437500000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P07AtanReduced * ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (26607856915082820667) (122743475446875000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (122743475446875000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122743475446875000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 122743475446875000000 + (26607856915082820667 : Int) * 1) * (122743475446875000000 : Int) = (149351332361957820667 : Int) * 1 * 122743475446875000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P07AtanReduced * ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (149351332361957820667) (122743475446875000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61371737723437500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (122743475446875000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149351332361957820667 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149351332361957820667 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4078011946635929333 : Int) * 122743475446875000000 * (149351332361957820667 : Int) = (-8156023893271858666 : Int) * 61371737723437500000 * (149351332361957820667 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P07AtanReduced - ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P07AtanReduced * ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8156023893271858666) (149351332361957820667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P07AtanRatio = N3.frac (-8156023893271858666) (149351332361957820667) := by simp only [q11EdgeS005G000082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (149351332361957820667 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (149351332361957820667 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-8156023893271858666 : Int) * 149351332361957820667 = (-8156023893271858666 : Int) * 149351332361957820667 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P07AtanReduced - ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P07AtanReduced * ((q11EdgeS005G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P07AtanDown_exact : rdn q11EdgeS005G000082P07AtanRatio = q11EdgeS005G000082P07AtanDown := by
  have hBridge1 : q11EdgeS005G000082P07AtanRatio = N3.frac (-8156023893271858666) (149351332361957820667) := by simp only [q11EdgeS005G000082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (149351332361957820667 : Nat) := by decide +kernel
  have hInt3 : (-60043944472 : Int) * 149351332361957820667 ≤ (-8156023893271858666 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8156023893271858666 : Int) * 1099511627776 < ((-60043944472 : Int)+1) * 149351332361957820667 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P07AtanRatio) = N3.frac (-60043944472) 1099511627776 := root129_rdn_cert (-60043944472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60043944472 : Int) * 137438953472 = (-7505493059 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P07AtanRatio) = q11EdgeS005G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P07AtanUp_exact : rup q11EdgeS005G000082P07AtanRatio = q11EdgeS005G000082P07AtanUp := by
  have hBridge1 : q11EdgeS005G000082P07AtanRatio = N3.frac (-8156023893271858666) (149351332361957820667) := by simp only [q11EdgeS005G000082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (149351332361957820667 : Nat) := by decide +kernel
  have hInt3 : ((-60043944471 : Int)-1) * 149351332361957820667 < (-8156023893271858666 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8156023893271858666 : Int) * 1099511627776 ≤ (-60043944471 : Int) * 149351332361957820667 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P07AtanRatio) = N3.frac (-60043944471) 1099511627776 := root129_rup_cert (-60043944471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P07AtanUp = N3.frac (-60043944471) (1099511627776) := by simp only [q11EdgeS005G000082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60043944471 : Int) * 1099511627776 = (-60043944471 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P07AtanRatio) = q11EdgeS005G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P07AtanH0 : Rat := ((8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G000082P07AtanH1 : Rat := ((146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G000082P07AtanH2 : Rat := ((4660884241495439183288453332442625553487786221853856100026075134903677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G000082P07AtanH3 : Rat := ((35242645427931479711847649120451868078858045679 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G000082P07AtanH4 : Rat := ((207277133411736114805295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P07AtanP1 : Rat := ((56332426058697177481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G000082P07AtanP2 : Rat := ((3173342225658584817159956456236013505361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G000082P07AtanP3 : Rat := ((178762066285853762304820282358267367803666229734087561975641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G000082P07AtanP4 : Rat := ((10070100881147780643508922764863825720406563330816989111701067495944786775740321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G000082P07AtanP5 : Rat := ((567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G000082P07AtanP6 : Rat := ((31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G000082P07AtanH6_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 6 0 = q11EdgeS005G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P07AtanH5_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 5 1 = q11EdgeS005G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-56332426058697177481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH6)) = q11EdgeS005G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 5 0 q11EdgeS005G000082P07AtanH6 q11EdgeS005G000082P07AtanH5 q11EdgeS005G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_336e402d29203393 : q11EdgeS005G000082P07AtanH4 = N3.frac (207277133411736114805295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanH4_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 4 2 = q11EdgeS005G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH4 = N3.frac (207277133411736114805295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_336e402d29203393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-56332426058697177481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-56332426058697177481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH5) = N3.frac (-56332426058697177481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-56332426058697177481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207277133411736114805295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH5)) = N3.frac (207277133411736114805295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207277133411736114805295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207277133411736114805295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH5)) = q11EdgeS005G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 4 1 q11EdgeS005G000082P07AtanH5 q11EdgeS005G000082P07AtanH4 q11EdgeS005G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5417460e6c97b66 : q11EdgeS005G000082P07AtanH3 = N3.frac (35242645427931479711847649120451868078858045679) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanH3_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 3 3 = q11EdgeS005G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH3 = N3.frac (35242645427931479711847649120451868078858045679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b5417460e6c97b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH4 = N3.frac (207277133411736114805295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_336e402d29203393
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-56332426058697177481 : Int) * (207277133411736114805295 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-11676423791575334906418374774733792373561895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH4) = N3.frac (-11676423791575334906418374774733792373561895) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-11676423791575334906418374774733792373561895 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35242645427931479711847649120451868078858045679 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH4)) = N3.frac (35242645427931479711847649120451868078858045679) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35242645427931479711847649120451868078858045679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35242645427931479711847649120451868078858045679 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH4)) = q11EdgeS005G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 3 2 q11EdgeS005G000082P07AtanH4 q11EdgeS005G000082P07AtanH3 q11EdgeS005G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04ec6e1b7ba6dcdc : q11EdgeS005G000082P07AtanH2 = N3.frac (4660884241495439183288453332442625553487786221853856100026075134903677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanH2_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 2 4 = q11EdgeS005G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH2 = N3.frac (4660884241495439183288453332442625553487786221853856100026075134903677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_04ec6e1b7ba6dcdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH3 = N3.frac (35242645427931479711847649120451868078858045679) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b5417460e6c97b66
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-56332426058697177481 : Int) * (35242645427931479711847649120451868078858045679 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1985303717681832227521406276705092143969809870259616465025068154599 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH3) = N3.frac (-1985303717681832227521406276705092143969809870259616465025068154599) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1985303717681832227521406276705092143969809870259616465025068154599 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4660884241495439183288453332442625553487786221853856100026075134903677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH3)) = N3.frac (4660884241495439183288453332442625553487786221853856100026075134903677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4660884241495439183288453332442625553487786221853856100026075134903677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4660884241495439183288453332442625553487786221853856100026075134903677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH3)) = q11EdgeS005G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 2 3 q11EdgeS005G000082P07AtanH3 q11EdgeS005G000082P07AtanH2 q11EdgeS005G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d51a55b944fa49fb : q11EdgeS005G000082P07AtanH1 = N3.frac (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanH1_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 1 5 = q11EdgeS005G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH1 = N3.frac (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d51a55b944fa49fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH2 = N3.frac (4660884241495439183288453332442625553487786221853856100026075134903677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_04ec6e1b7ba6dcdc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56332426058697177481 : Int) * (4660884241495439183288453332442625553487786221853856100026075134903677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-262558916902188706671551092597801637709930446609100377999309707954866422651684146708497637 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH2) = N3.frac (-262558916902188706671551092597801637709930446609100377999309707954866422651684146708497637) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-262558916902188706671551092597801637709930446609100377999309707954866422651684146708497637 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH2)) = N3.frac (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH2)) = q11EdgeS005G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 1 4 q11EdgeS005G000082P07AtanH2 q11EdgeS005G000082P07AtanH1 q11EdgeS005G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3a21eb95d8d8ee1 : q11EdgeS005G000082P07AtanH0 = N3.frac (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanH0_exact : hsum (-q11EdgeS005G000082P07AtanDown ^ 2) 0 6 = q11EdgeS005G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge8 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (-56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P07AtanH0 = N3.frac (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3a21eb95d8d8ee1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P07AtanH1 = N3.frac (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d51a55b944fa49fb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56332426058697177481 : Int) * (146785975624743525645831872039454184363192944221150672714797078979814533654014184330905500443 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-8268810118334590890390236720043090462016247347994529116352339907029545950567811740124011642460874110941895124083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH1) = N3.frac (-8268810118334590890390236720043090462016247347994529116352339907029545950567811740124011642460874110941895124083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-8268810118334590890390236720043090462016247347994529116352339907029545950567811740124011642460874110941895124083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH1)) = N3.frac (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P07AtanDown ^ 2)) * q11EdgeS005G000082P07AtanH1)) = q11EdgeS005G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P07AtanDown ^ 2) 0 5 q11EdgeS005G000082P07AtanH1 q11EdgeS005G000082P07AtanH0 q11EdgeS005G000082P07AtanH1_exact hBridge33
theorem q11EdgeS005G000082P07AtanP0_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35c5dba13fd29323 : q11EdgeS005G000082P07AtanP1 = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP1_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP1 = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_35c5dba13fd29323
  have hBridge2 : q11EdgeS005G000082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP0 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56332426058697177481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (56332426058697177481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP0 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 0 q11EdgeS005G000082P07AtanP0 q11EdgeS005G000082P07AtanP1 q11EdgeS005G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_105ea3cd319c1245 : q11EdgeS005G000082P07AtanP2 = N3.frac (3173342225658584817159956456236013505361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP2_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP2 = N3.frac (3173342225658584817159956456236013505361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_105ea3cd319c1245
  have hBridge2 : q11EdgeS005G000082P07AtanP1 = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_35c5dba13fd29323
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56332426058697177481 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3173342225658584817159956456236013505361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP1 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (3173342225658584817159956456236013505361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3173342225658584817159956456236013505361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3173342225658584817159956456236013505361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP1 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 1 q11EdgeS005G000082P07AtanP1 q11EdgeS005G000082P07AtanP2 q11EdgeS005G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1eb8cf93752b2d9 : q11EdgeS005G000082P07AtanP3 = N3.frac (178762066285853762304820282358267367803666229734087561975641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP3_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP3 = N3.frac (178762066285853762304820282358267367803666229734087561975641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1eb8cf93752b2d9
  have hBridge2 : q11EdgeS005G000082P07AtanP2 = N3.frac (3173342225658584817159956456236013505361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_105ea3cd319c1245
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3173342225658584817159956456236013505361 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (178762066285853762304820282358267367803666229734087561975641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP2 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (178762066285853762304820282358267367803666229734087561975641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178762066285853762304820282358267367803666229734087561975641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (178762066285853762304820282358267367803666229734087561975641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP2 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 2 q11EdgeS005G000082P07AtanP2 q11EdgeS005G000082P07AtanP3 q11EdgeS005G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5eba714eac276422 : q11EdgeS005G000082P07AtanP4 = N3.frac (10070100881147780643508922764863825720406563330816989111701067495944786775740321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP4_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP4 = N3.frac (10070100881147780643508922764863825720406563330816989111701067495944786775740321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5eba714eac276422
  have hBridge2 : q11EdgeS005G000082P07AtanP3 = N3.frac (178762066285853762304820282358267367803666229734087561975641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1eb8cf93752b2d9
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178762066285853762304820282358267367803666229734087561975641 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (10070100881147780643508922764863825720406563330816989111701067495944786775740321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP3 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (10070100881147780643508922764863825720406563330816989111701067495944786775740321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10070100881147780643508922764863825720406563330816989111701067495944786775740321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (10070100881147780643508922764863825720406563330816989111701067495944786775740321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP3 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 3 q11EdgeS005G000082P07AtanP3 q11EdgeS005G000082P07AtanP4 q11EdgeS005G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c08c413fada71466 : q11EdgeS005G000082P07AtanP5 = N3.frac (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP5_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP5 = N3.frac (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c08c413fada71466
  have hBridge2 : q11EdgeS005G000082P07AtanP4 = N3.frac (10070100881147780643508922764863825720406563330816989111701067495944786775740321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5eba714eac276422
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10070100881147780643508922764863825720406563330816989111701067495944786775740321 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP4 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP4 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 4 q11EdgeS005G000082P07AtanP4 q11EdgeS005G000082P07AtanP5 q11EdgeS005G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f631f05ce2c22f7 : q11EdgeS005G000082P07AtanP6 = N3.frac (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanP6_exact : (q11EdgeS005G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P07AtanP6 = N3.frac (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1f631f05ce2c22f7
  have hBridge2 : q11EdgeS005G000082P07AtanP5 = N3.frac (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c08c413fada71466
  have hBridge3 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7505493059 : Int) * (-7505493059 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56332426058697177481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P07AtanDown ^ 2) = (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanDown) := pow_two q11EdgeS005G000082P07AtanDown
  have hBridge10 : (q11EdgeS005G000082P07AtanDown ^ 2) = N3.frac (56332426058697177481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (567273213290878646837004539412706492608032627854918289983937445455877093756801625101077366904911401 : Int) * (56332426058697177481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P07AtanP5 * (q11EdgeS005G000082P07AtanDown ^ 2)) = N3.frac (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P07AtanP5 * (q11EdgeS005G000082P07AtanDown ^ 2)) = q11EdgeS005G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P07AtanDown ^ 2) 5 q11EdgeS005G000082P07AtanP5 q11EdgeS005G000082P07AtanP6 q11EdgeS005G000082P07AtanP5_exact hBridge19
def q11EdgeS005G000082P07AtanSeries : QI := ⟨((-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491 : Rat) / (45045 * 2 ^ 481)), ((-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G000082P07AtanShifted : QI := ⟨((10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G000082P07AtanPositive : QI := ⟨((10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G000082P07AtanValue : QI := ⟨((56225196775 : Rat) / 137438953472), ((224900787101 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8634f06f840bd451 : q11EdgeS005G000082P07AtanSeries.lo = N3.frac (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baa5310f32fdb89f : q11EdgeS005G000082P07AtanSeries.hi = N3.frac (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanSeries_exact : atser q11EdgeS005G000082P07AtanRatio = q11EdgeS005G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P07AtanRatio q11EdgeS005G000082P07AtanDown q11EdgeS005G000082P07AtanUp q11EdgeS005G000082P07AtanH0 q11EdgeS005G000082P07AtanP6 q11EdgeS005G000082P07AtanSeries
    q11EdgeS005G000082P07AtanDown_exact q11EdgeS005G000082P07AtanUp_exact q11EdgeS005G000082P07AtanH0_exact q11EdgeS005G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07AtanDown = N3.frac (-7505493059) (137438953472) := by simp only [q11EdgeS005G000082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P07AtanUp = N3.frac (-60043944471) (1099511627776) := by simp only [q11EdgeS005G000082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P07AtanH0 = N3.frac (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3a21eb95d8d8ee1
  have hBridge7 : q11EdgeS005G000082P07AtanP6 = N3.frac (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1f631f05ce2c22f7
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7505493059 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7505493059 : Int) * (8324736040376469514977949237584010976591285545386549703332429193644693228600081283020034226466440047238848509320077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-62481248569052735691592094540741136314185705140785778270320056482509211939442210356542681444686299870990809601854334732845543 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) = N3.frac (-62481248569052735691592094540741136314185705140785778270320056482509211939442210356542681444686299870990809601854334732845543) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G000082P07AtanDown) = N3.frac (7505493059) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7505493059) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7505493059 : Int) * (31955876342787974328677564289955146682871837517397429030005660520712433524275464269451645330912933302918566155077360881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) = N3.frac (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat)) = N3.frac (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-62481248569052735691592094540741136314185705140785778270320056482509211939442210356542681444686299870990809601854334732845543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) - (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat))) = N3.frac (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-62481248569052735691592094540741136314185705140785778270320056482509211939442210356542681444686299870990809601854334732845543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (239844608085057446032559643427284616849621450673402195329152587768917495551448405078371829767296779038385242719165449700383624979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15343086410617763423717163550221264723935469612983389293112057547500514170127619707389828516685375735189613578055925424280387652442470160415339608021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) + (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat))) = N3.frac (-15343086410617763423717163550221264723935469612983389293112057547500514170127619707389828516685375735189613578055925424280387652442470160415339608021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-60043944471 : Int) * 137438953472 - (-7505493059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G000082P07AtanUp - q11EdgeS005G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15343086410617763423717163550221264723935469612983389293112057547500514170127619707389828516685375735189613578055925424280387652442470160415339608021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) + (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P07AtanUp - q11EdgeS005G000082P07AtanDown)) = N3.frac (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G000082P07AtanSeries.lo = N3.frac (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8634f06f840bd451
  have hBridge53 : q11EdgeS005G000082P07AtanSeries.hi = N3.frac (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_baa5310f32fdb89f
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) - (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat))) = q11EdgeS005G000082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G000082P07AtanDown * q11EdgeS005G000082P07AtanH0) + (((-q11EdgeS005G000082P07AtanDown) * q11EdgeS005G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P07AtanUp - q11EdgeS005G000082P07AtanDown)) = q11EdgeS005G000082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a5ad84050245923 : q11EdgeS005G000082P07AtanShifted.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e4e20f500716538 : q11EdgeS005G000082P07AtanShifted.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanShifted_exact : atanS q11EdgeS005G000082P07AtanReduced = q11EdgeS005G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P07AtanReduced q11EdgeS005G000082P07AtanRatio q11EdgeS005G000082P07AtanIndex q11EdgeS005G000082P07AtanSeries q11EdgeS005G000082P07AtanShifted
    q11EdgeS005G000082P07AtanIndex_exact q11EdgeS005G000082P07AtanRatio_exact q11EdgeS005G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P07AtanSeries.lo = N3.frac (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8634f06f840bd451
  have hBridge9 : q11EdgeS005G000082P07AtanSeries.hi = N3.frac (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_baa5310f32fdb89f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-15343086410617765085840297579669365729573798564065784060988710714177727801155052945988072688222822928306393865422604160290119696259036584073860712491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G000082P07AtanSeries.lo) = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-15343086410361978655467979078465059326073632392280578550204555656677235060580026764162734692808592329881789517034952394704182496309532143771894708181 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G000082P07AtanSeries.hi) = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P07AtanShifted.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a5ad84050245923
  have hBridge21 : q11EdgeS005G000082P07AtanShifted.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e4e20f500716538
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G000082P07AtanSeries.lo) = q11EdgeS005G000082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G000082P07AtanSeries.hi) = q11EdgeS005G000082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b3a43c8ec05a40e1 : q11EdgeS005G000082P07AtanPositive.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_626f4ec43bdd9e6c : q11EdgeS005G000082P07AtanPositive.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P07AtanPositive_exact : atanP q11EdgeS005G000082P07AtanMagnitude = q11EdgeS005G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P07AtanMagnitude q11EdgeS005G000082P07AtanReduced q11EdgeS005G000082P07AtanShifted q11EdgeS005G000082P07AtanPositive
    q11EdgeS005G000082P07AtanReduced_exact q11EdgeS005G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07AtanMagnitude = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (26607856915082820667 : Int) * 1 ≤ (1 : Int) * 61371737723437500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P07AtanShifted.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a5ad84050245923
  have hBridge10 : q11EdgeS005G000082P07AtanShifted.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e4e20f500716538
  have hBridge11 : q11EdgeS005G000082P07AtanPositive.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3a43c8ec05a40e1
  have hBridge12 : q11EdgeS005G000082P07AtanPositive.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_626f4ec43bdd9e6c
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P07AtanShifted.lo = q11EdgeS005G000082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P07AtanShifted.hi = q11EdgeS005G000082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P07AtanValue_exact : atanI q11EdgeS005G000082P07AtanArgument = q11EdgeS005G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P07AtanArgument q11EdgeS005G000082P07AtanMagnitude q11EdgeS005G000082P07AtanPositive q11EdgeS005G000082P07AtanValue
    q11EdgeS005G000082P07AtanMagnitude_exact q11EdgeS005G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07AtanArgument = N3.frac (26607856915082820667) (61371737723437500000) := by simp only [q11EdgeS005G000082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (61371737723437500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 61371737723437500000 ≤ (26607856915082820667 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P07AtanPositive.lo = N3.frac (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3a43c8ec05a40e1
  have hBridge10 : q11EdgeS005G000082P07AtanPositive.hi = N3.frac (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_626f4ec43bdd9e6c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (449801574200 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15384926801237919034669997072558306743715623969913797330225864951030810485900346057062312171024077500608507233256012241091070898539254821435500958335563830631858176 rfl
  have hInt13 : (10972251073361594711078446793156456748942793831168405099183466878446387125476732202919860039634341273786367624627519748954114076342727675442836751550210738931432901 : Int) * 1099511627776 < ((449801574200 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11436050113927766630953486054279075809851423785583872936965206606266871317828967289479891429381614760304274312833877538634090475452433108027283041664436169368141823 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P07AtanPositive.lo) = N3.frac (449801574200) 1099511627776 := root129_rdn_cert (449801574200 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((449801574202 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3077020223394126765492707037665754908690556468867294522640086335261593196143532694055409606585911684590566002808485827219251000735407129946170892870600107136909311 rfl
  have hInt17 : (2194450214677197681203679868200502816456217271982759233781491773977492680671593229225291048899854538691699693848169388581482262140765230426980911414605805196397887 : Int) * 1099511627776 ≤ (449801574202 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2287175159639010367631989587701721602022853082232239530798127976197943164602329975253031113495226767591990306409492128725781274062930455946385907129399892863090688 rfl
  have hBridge18 : (rup q11EdgeS005G000082P07AtanPositive.hi) = N3.frac (449801574202) 1099511627776 := root129_rup_cert (449801574202 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P07AtanValue.lo = N3.frac (56225196775) (137438953472) := by simp only [q11EdgeS005G000082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P07AtanValue.hi = N3.frac (224900787101) (549755813888) := by simp only [q11EdgeS005G000082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (449801574200 : Int) * 137438953472 = (56225196775 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P07AtanPositive.lo) = q11EdgeS005G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (449801574202 : Int) * 549755813888 = (224900787101 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P07AtanPositive.hi) = q11EdgeS005G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P07 : EV := ⟨⟨((48760452321 : Rat) / 1099511627776), ((24380226417 : Rat) / 549755813888)⟩, ⟨((83655685899 : Rat) / 549755813888), ((167311372899 : Rat) / 1099511627776)⟩, ⟨((56225196775 : Rat) / 137438953472), ((224900787101 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G000082P07AtU_exact : edge q11EdgeS005G000082P07U q11EdgeS005G000082Y = q11EdgeS005G000082P07 := by
  refine q11Edge082_exact q11EdgeS005G000082P07U q11EdgeS005G000082Y q11EdgeS005G000082P07LogArgument q11EdgeS005G000082P07AtanArgument q11EdgeS005G000082P07LogValue q11EdgeS005G000082P07AtanValue q11EdgeS005G000082P07
    q11EdgeS005G000082P07LogArgument_exact q11EdgeS005G000082P07AtanArgument_exact q11EdgeS005G000082P07LogValue_exact q11EdgeS005G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P07U = N3.frac (26607856915082820667) (57449286845135805625) := by simp only [q11EdgeS005G000082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (57449286845135805625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 57449286845135805625 ≤ (26607856915082820667 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P07LogValue.lo = N3.frac (83655685899) (274877906944) := by simp only [q11EdgeS005G000082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P07LogValue.hi = N3.frac (167311372899) (549755813888) := by simp only [q11EdgeS005G000082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (83655685899 : Int) * (549755813888 : Int) = (83655685899 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) = N3.frac (83655685899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (167311372899 : Int) * (1099511627776 : Int) = (167311372899 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) = N3.frac (167311372899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P07AtanValue.lo = N3.frac (56225196775) (137438953472) := by simp only [q11EdgeS005G000082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P07AtanValue.hi = N3.frac (224900787101) (549755813888) := by simp only [q11EdgeS005G000082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((83655685899 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-466100127989 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-466100127989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (31583079446832806635262443520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (26607856915082820667 : Int) * (-466100127989 : Int) * (31583079446832806635262443520000 : Int) = (-12401925513633101417423834348663 : Int) * 57449286845135805625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-12401925513633101417423834348663) (31583079446832806635262443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (56225196775 : Int) * (394788493085410082940780544 : Int) = (172531901496198198345703125 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.lo) = N3.frac (172531901496198198345703125) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (31583079446832806635262443520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (31583079446832806635262443520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12401925513633101417423834348663 : Int) * 394788493085410082940780544 + (172531901496198198345703125 : Int) * 31583079446832806635262443520000) * (31583079446832806635262443520000 : Int) = (1400626606062754450232415651337 : Int) * 31583079446832806635262443520000 * 394788493085410082940780544 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.lo)) = N3.frac (1400626606062754450232415651337) (31583079446832806635262443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((167311372899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-932200254877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-932200254877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (57449286845135805625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (26607856915082820667 : Int) * (-932200254877 : Int) * (63166158893665613270524887040000 : Int) = (-24803850997970952371341483142959 : Int) * 57449286845135805625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-24803850997970952371341483142959) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (224900787101 : Int) * (1579153972341640331763122176 : Int) = (690127605987861380268984375 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.hi) = N3.frac (690127605987861380268984375) (1579153972341640331763122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1579153972341640331763122176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-24803850997970952371341483142959 : Int) * 1579153972341640331763122176 + (690127605987861380268984375 : Int) * 63166158893665613270524887040000) * (63166158893665613270524887040000 : Int) = (2801253241543502839417891857041 : Int) * 63166158893665613270524887040000 * 1579153972341640331763122176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.hi)) = N3.frac (2801253241543502839417891857041) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (31583079446832806635262443520000 : Nat) := by decide +kernel
  have hInt79 : (48760452321 : Int) * 31583079446832806635262443520000 ≤ (1400626606062754450232415651337 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1400626606062754450232415651337 : Int) * 1099511627776 < ((48760452321 : Int)+1) * 31583079446832806635262443520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.lo))) = N3.frac (48760452321) 1099511627776 := root129_rdn_cert (48760452321 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (63166158893665613270524887040000 : Nat) := by decide +kernel
  have hInt83 : ((48760452834 : Int)-1) * 63166158893665613270524887040000 < (2801253241543502839417891857041 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2801253241543502839417891857041 : Int) * 1099511627776 ≤ (48760452834 : Int) * 63166158893665613270524887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.hi))) = N3.frac (48760452834) 1099511627776 := root129_rup_cert (48760452834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P07.g.lo = N3.frac (48760452321) (1099511627776) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (48760452321 : Int) * 1099511627776 = (48760452321 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.lo))) = q11EdgeS005G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P07.g.hi = N3.frac (24380226417) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (48760452834 : Int) * 549755813888 = (24380226417 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P07AtanValue.hi))) = q11EdgeS005G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P07.l.lo = N3.frac (83655685899) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (83655685899 : Int) * 549755813888 = (83655685899 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.lo) = q11EdgeS005G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P07.l.hi = N3.frac (167311372899) (1099511627776) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (167311372899 : Int) * 1099511627776 = (167311372899 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P07LogValue.hi) = q11EdgeS005G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P07.a.lo = N3.frac (56225196775) (137438953472) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (56225196775 : Int) * 137438953472 = (56225196775 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P07AtanValue.lo = q11EdgeS005G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P07.a.hi = N3.frac (224900787101) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (224900787101 : Int) * 549755813888 = (224900787101 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P07AtanValue.hi = q11EdgeS005G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P07_exact : edge (q11EdgeS005G000082X - pinnedEdge 7) q11EdgeS005G000082Y = q11EdgeS005G000082P07 := by
  rw [q11EdgeS005G000082P07U_exact]
  exact q11EdgeS005G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
