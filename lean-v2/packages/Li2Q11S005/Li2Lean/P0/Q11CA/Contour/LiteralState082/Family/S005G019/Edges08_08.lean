/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082P08U : Rat := ((-270760528632037267121 : Rat) / 336019785482100605000)
def q11EdgeS005G019082P08LogArgument : Rat := ((178969548595309943244103169305782307628641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082P08AtanArgument : Rat := ((-270760528632037267121 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082P08U_exact : q11EdgeS005G019082X - pinnedEdge 8 = q11EdgeS005G019082P08U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (40 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (-270760528632037267121 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 8) = N3.frac (-270760528632037267121) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P08U = N3.frac (-270760528632037267121) (336019785482100605000) := by simp only [q11EdgeS005G019082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-270760528632037267121 : Int) * 336019785482100605000 = (-270760528632037267121 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 8) = q11EdgeS005G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P08LogArgument_exact : q11EdgeS005G019082P08U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P08LogArgument := by
  have hBridge1 : q11EdgeS005G019082P08U = N3.frac (-270760528632037267121) (336019785482100605000) := by simp only [q11EdgeS005G019082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-270760528632037267121 : Int) * (-270760528632037267121 : Int) * (112909296235436908513360843341366025000000 : Int) = (73311263865100272722189106805782307628641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08U * q11EdgeS005G019082P08U) = N3.frac (73311263865100272722189106805782307628641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08U ^ 2) = (q11EdgeS005G019082P08U * q11EdgeS005G019082P08U) := pow_two q11EdgeS005G019082P08U
  have hBridge8 : (q11EdgeS005G019082P08U ^ 2) = N3.frac (73311263865100272722189106805782307628641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((73311263865100272722189106805782307628641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P08U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P08LogArgument = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 = (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P08U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P08AtanArgument_exact : q11EdgeS005G019082P08U / q11EdgeS005G019082Y = q11EdgeS005G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P08U = N3.frac (-270760528632037267121) (336019785482100605000) := by simp only [q11EdgeS005G019082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-270760528632037267121 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (-270760528632037267121 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08U / q11EdgeS005G019082Y) = N3.frac (-270760528632037267121) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P08AtanArgument = N3.frac (-270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-270760528632037267121 : Int) * 325051203243750000000 = (-270760528632037267121 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P08U / q11EdgeS005G019082Y) = q11EdgeS005G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P08LogK : Int := 1
def q11EdgeS005G019082P08LogDown : Rat := ((435701723107 : Rat) / 549755813888)
def q11EdgeS005G019082P08LogUp : Rat := ((871403446215 : Rat) / 1099511627776)
def q11EdgeS005G019082P08LogY : Rat := ((-114054090781 : Rat) / 985457536995)
theorem q11EdgeS005G019082P08LogK_exact : logRed q11EdgeS005G019082P08LogArgument = q11EdgeS005G019082P08LogK := by
  have hBridge1 : q11EdgeS005G019082P08LogArgument = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-39168655297690028082219564941838424163039 : Int) * 178969548595309943244103169305782307628641 + (62085202825954485753149462229403476075810 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P08LogArgument.num = (178969548595309943244103169305782307628641 : Int) ∧ q11EdgeS005G019082P08LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-39168655297690028082219564941838424163039) (62085202825954485753149462229403476075810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 178969548595309943244103169305782307628641 := by decide +kernel
  have hInt6 : (178969548595309943244103169305782307628641 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 178969548595309943244103169305782307628641 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (178969548595309943244103169305782307628641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P08LogArgument / pow2z (1 : Int)) = N3.frac (178969548595309943244103169305782307628641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (225818592470873817026721686682732050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (178969548595309943244103169305782307628641 : Int) * 3 ≤ (4 : Int) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (225818592470873817026721686682732050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 225818592470873817026721686682732050000000 ≤ (178969548595309943244103169305782307628641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 178969548595309943244103169305782307628641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G019082P08LogDown_exact : rdn (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK) = q11EdgeS005G019082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogArgument = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178969548595309943244103169305782307628641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK) = N3.frac (178969548595309943244103169305782307628641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225818592470873817026721686682732050000000 : Nat) := by decide +kernel
  have hInt17 : (871403446214 : Int) * 225818592470873817026721686682732050000000 ≤ (178969548595309943244103169305782307628641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (178969548595309943244103169305782307628641 : Int) * 1099511627776 < ((871403446214 : Int)+1) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK)) = N3.frac (871403446214) 1099511627776 := root129_rdn_cert (871403446214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P08LogDown = N3.frac (435701723107) (549755813888) := by simp only [q11EdgeS005G019082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871403446214 : Int) * 549755813888 = (435701723107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK)) = q11EdgeS005G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P08LogUp_exact : rup (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK) = q11EdgeS005G019082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogArgument = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178969548595309943244103169305782307628641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (178969548595309943244103169305782307628641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK) = N3.frac (178969548595309943244103169305782307628641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225818592470873817026721686682732050000000 : Nat) := by decide +kernel
  have hInt17 : ((871403446215 : Int)-1) * 225818592470873817026721686682732050000000 < (178969548595309943244103169305782307628641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (178969548595309943244103169305782307628641 : Int) * 1099511627776 ≤ (871403446215 : Int) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK)) = N3.frac (871403446215) 1099511627776 := root129_rup_cert (871403446215 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P08LogUp = N3.frac (871403446215) (1099511627776) := by simp only [q11EdgeS005G019082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871403446215 : Int) * 1099511627776 = (871403446215 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P08LogArgument / pow2z q11EdgeS005G019082P08LogK)) = q11EdgeS005G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P08LogY_exact : logCoordinate q11EdgeS005G019082P08LogDown = q11EdgeS005G019082P08LogY := by
  have hBridge1 : q11EdgeS005G019082P08LogDown = N3.frac (435701723107) (549755813888) := by simp only [q11EdgeS005G019082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((435701723107 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114054090781 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P08LogDown - (1 : Rat)) = N3.frac (-114054090781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((435701723107 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985457536995 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P08LogDown + (1 : Rat)) = N3.frac (985457536995) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-114054090781 : Int) * 549755813888 * (985457536995 : Int) = (-114054090781 : Int) * 549755813888 * (985457536995 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P08LogDown - (1 : Rat)) / (q11EdgeS005G019082P08LogDown + (1 : Rat))) = N3.frac (-114054090781) (985457536995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P08LogDown = ((q11EdgeS005G019082P08LogDown - (1 : Rat)) / (q11EdgeS005G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P08LogDown = N3.frac (-114054090781) (985457536995) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-114054090781 : Int) * 985457536995 = (-114054090781 : Int) * 985457536995 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P08LogDown = q11EdgeS005G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P08LogH0 : Rat := ((7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548 : Rat) / 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125)
def q11EdgeS005G019082P08LogH1 : Rat := ((2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143 : Rat) / 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125)
def q11EdgeS005G019082P08LogH2 : Rat := ((1582284589044541867726642785911203561609743642446976735847284395158040288 : Rat) / 7835662258929289234612006738879526261447632056321963262395244811425828125)
def q11EdgeS005G019082P08LogH3 : Rat := ((1164802146622651652157650004460599545288955663983 : Rat) / 8068631426740149060441049444596907814425197283125)
def q11EdgeS005G019082P08LogH4 : Rat := ((133326754938736975711604 : Rat) / 1186932458824752192214475)
def q11EdgeS005G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P08LogP1 : Rat := ((13008335623880589189961 : Rat) / 971126557220251793630025)
def q11EdgeS005G019082P08LogP2 : Rat := ((169216795703520797587772217882882170143181521 : Rat) / 943086790138458981090512272745093121166581500625)
def q11EdgeS005G019082P08LogP3 : Rat := ((2201228871709033418838749215359146755929162798754016577964773910681 : Rat) / 915856627667059780668935852596308264325047902686982718981262380556265625)
def q11EdgeS005G019082P08LogP4 : Rat := ((28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441 : Rat) / 889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625)
def q11EdgeS005G019082P08LogP5 : Rat := ((372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801 : Rat) / 863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625)
def q11EdgeS005G019082P08LogP6 : Rat := ((4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761 : Rat) / 838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625)
theorem q11EdgeS005G019082P08LogH6_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 6 0 = q11EdgeS005G019082P08LogH6 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P08LogH5_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 5 1 = q11EdgeS005G019082P08LogH5 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971126557220251793630025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH6)) = q11EdgeS005G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 5 0 q11EdgeS005G019082P08LogH6 q11EdgeS005G019082P08LogH5 q11EdgeS005G019082P08LogH6_exact hBridge32
theorem q11EdgeS005G019082P08LogH4_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 4 2 = q11EdgeS005G019082P08LogH4 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH4 = N3.frac (133326754938736975711604) (1186932458824752192214475) := by simp only [q11EdgeS005G019082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10682392129422769729930275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (1 : Int) * (10682392129422769729930275 : Int) = (13008335623880589189961 : Int) * 971126557220251793630025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH5) = N3.frac (13008335623880589189961) (10682392129422769729930275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10682392129422769729930275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1186932458824752192214475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10682392129422769729930275 + (13008335623880589189961 : Int) * 9) * (1186932458824752192214475 : Int) = (133326754938736975711604 : Int) * 9 * 10682392129422769729930275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH5)) = N3.frac (133326754938736975711604) (1186932458824752192214475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1186932458824752192214475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1186932458824752192214475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133326754938736975711604 : Int) * 1186932458824752192214475 = (133326754938736975711604 : Int) * 1186932458824752192214475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH5)) = q11EdgeS005G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 4 1 q11EdgeS005G019082P08LogH5 q11EdgeS005G019082P08LogH4 q11EdgeS005G019082P08LogH5_exact hBridge32
theorem q11EdgeS005G019082P08LogH3_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 3 3 = q11EdgeS005G019082P08LogH3 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH3 = N3.frac (1164802146622651652157650004460599545288955663983) (8068631426740149060441049444596907814425197283125) := by simp only [q11EdgeS005G019082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH4 = N3.frac (133326754938736975711604) (1186932458824752192214475) := by simp only [q11EdgeS005G019082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1186932458824752192214475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1152661632391449865777292777799558259203599611875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (133326754938736975711604 : Int) * (1152661632391449865777292777799558259203599611875 : Int) = (1734359175885969482908175237291612297908007444 : Int) * 971126557220251793630025 * 1186932458824752192214475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH4) = N3.frac (1734359175885969482908175237291612297908007444) (1152661632391449865777292777799558259203599611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1152661632391449865777292777799558259203599611875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8068631426740149060441049444596907814425197283125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1152661632391449865777292777799558259203599611875 + (1734359175885969482908175237291612297908007444 : Int) * 7) * (8068631426740149060441049444596907814425197283125 : Int) = (1164802146622651652157650004460599545288955663983 : Int) * 7 * 1152661632391449865777292777799558259203599611875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH4)) = N3.frac (1164802146622651652157650004460599545288955663983) (8068631426740149060441049444596907814425197283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8068631426740149060441049444596907814425197283125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8068631426740149060441049444596907814425197283125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1164802146622651652157650004460599545288955663983 : Int) * 8068631426740149060441049444596907814425197283125 = (1164802146622651652157650004460599545288955663983 : Int) * 8068631426740149060441049444596907814425197283125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH4)) = q11EdgeS005G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 3 2 q11EdgeS005G019082P08LogH4 q11EdgeS005G019082P08LogH3 q11EdgeS005G019082P08LogH4_exact hBridge32
theorem q11EdgeS005G019082P08LogH2_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 2 4 = q11EdgeS005G019082P08LogH2 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH2 = N3.frac (1582284589044541867726642785911203561609743642446976735847284395158040288) (7835662258929289234612006738879526261447632056321963262395244811425828125) := by simp only [q11EdgeS005G019082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH3 = N3.frac (1164802146622651652157650004460599545288955663983) (8068631426740149060441049444596907814425197283125) := by simp only [q11EdgeS005G019082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8068631426740149060441049444596907814425197283125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (1164802146622651652157650004460599545288955663983 : Int) * (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) = (15152137258684020804241438135298309320217231182584083368235432872874663 : Int) * 971126557220251793630025 * 8068631426740149060441049444596907814425197283125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH3) = N3.frac (15152137258684020804241438135298309320217231182584083368235432872874663) (7835662258929289234612006738879526261447632056321963262395244811425828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7835662258929289234612006738879526261447632056321963262395244811425828125 + (15152137258684020804241438135298309320217231182584083368235432872874663 : Int) * 5) * (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) = (1582284589044541867726642785911203561609743642446976735847284395158040288 : Int) * 5 * 7835662258929289234612006738879526261447632056321963262395244811425828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH3)) = N3.frac (1582284589044541867726642785911203561609743642446976735847284395158040288) (7835662258929289234612006738879526261447632056321963262395244811425828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1582284589044541867726642785911203561609743642446976735847284395158040288 : Int) * 7835662258929289234612006738879526261447632056321963262395244811425828125 = (1582284589044541867726642785911203561609743642446976735847284395158040288 : Int) * 7835662258929289234612006738879526261447632056321963262395244811425828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH3)) = q11EdgeS005G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 2 3 q11EdgeS005G019082P08LogH3 q11EdgeS005G019082P08LogH2 q11EdgeS005G019082P08LogH3_exact hBridge32
theorem q11EdgeS005G019082P08LogH1_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 1 5 = q11EdgeS005G019082P08LogH1 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH1 = N3.frac (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143) (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125) := by simp only [q11EdgeS005G019082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH2 = N3.frac (1582284589044541867726642785911203561609743642446976735847284395158040288) (7835662258929289234612006738879526261447632056321963262395244811425828125) := by simp only [q11EdgeS005G019082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7835662258929289234612006738879526261447632056321963262395244811425828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (1582284589044541867726642785911203561609743642446976735847284395158040288 : Int) * (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) = (20582888986785372216217948276414426184716054535533284672881743545059516229793393951786123148768 : Int) * 971126557220251793630025 * 7835662258929289234612006738879526261447632056321963262395244811425828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH2) = N3.frac (20582888986785372216217948276414426184716054535533284672881743545059516229793393951786123148768) (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 + (20582888986785372216217948276414426184716054535533284672881743545059516229793393951786123148768 : Int) * 3) * (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) = (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143 : Int) * 3 * 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH2)) = N3.frac (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143) (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143 : Int) * 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 = (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143 : Int) * 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH2)) = q11EdgeS005G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 1 4 q11EdgeS005G019082P08LogH2 q11EdgeS005G019082P08LogH1 q11EdgeS005G019082P08LogH2_exact hBridge32
theorem q11EdgeS005G019082P08LogH0_exact : hsum (q11EdgeS005G019082P08LogY ^ 2) 0 6 = q11EdgeS005G019082P08LogH0 := by
  have hBridge1 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge8 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P08LogH0 = N3.frac (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548) (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125) := by simp only [q11EdgeS005G019082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P08LogH1 = N3.frac (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143) (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125) := by simp only [q11EdgeS005G019082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13008335623880589189961 : Int) * (2557056126671672648107615502946311082742532311334126463128920225878061441791815150071664619633143 : Int) * (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) = (33263044304845235716643658708765604849374121287981607300266516497197022902661761241496768129884014076854701571358477423 : Int) * 971126557220251793630025 * 7609419713054661827674192664009689969673448770395779535368115446999005776686065268359635489453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH1) = N3.frac (33263044304845235716643658708765604849374121287981607300266516497197022902661761241496768129884014076854701571358477423) (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 + (33263044304845235716643658708765604849374121287981607300266516497197022902661761241496768129884014076854701571358477423 : Int) * 1) * (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) = (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548 : Int) * 1 * 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH1)) = N3.frac (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548) (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548 : Int) * 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 = (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548 : Int) * 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P08LogY ^ 2) * q11EdgeS005G019082P08LogH1)) = q11EdgeS005G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 0 5 q11EdgeS005G019082P08LogH1 q11EdgeS005G019082P08LogH0 q11EdgeS005G019082P08LogH1_exact hBridge32
theorem q11EdgeS005G019082P08LogP0_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P08LogP0 := by
  have hBridge1 : q11EdgeS005G019082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P08LogP1_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P08LogP1 := by
  have hBridge1 : q11EdgeS005G019082P08LogP1 = N3.frac (13008335623880589189961) (971126557220251793630025) := by simp only [q11EdgeS005G019082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13008335623880589189961 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 1 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP0 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13008335623880589189961 : Int) * 971126557220251793630025 = (13008335623880589189961 : Int) * 971126557220251793630025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP0 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 0 q11EdgeS005G019082P08LogP0 q11EdgeS005G019082P08LogP1 q11EdgeS005G019082P08LogP0_exact hBridge19
theorem q11EdgeS005G019082P08LogP2_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P08LogP2 := by
  have hBridge1 : q11EdgeS005G019082P08LogP2 = N3.frac (169216795703520797587772217882882170143181521) (943086790138458981090512272745093121166581500625) := by simp only [q11EdgeS005G019082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP1 = N3.frac (13008335623880589189961) (971126557220251793630025) := by simp only [q11EdgeS005G019082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (943086790138458981090512272745093121166581500625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13008335623880589189961 : Int) * (13008335623880589189961 : Int) * (943086790138458981090512272745093121166581500625 : Int) = (169216795703520797587772217882882170143181521 : Int) * 971126557220251793630025 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP1 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (169216795703520797587772217882882170143181521) (943086790138458981090512272745093121166581500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943086790138458981090512272745093121166581500625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (943086790138458981090512272745093121166581500625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (169216795703520797587772217882882170143181521 : Int) * 943086790138458981090512272745093121166581500625 = (169216795703520797587772217882882170143181521 : Int) * 943086790138458981090512272745093121166581500625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP1 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 1 q11EdgeS005G019082P08LogP1 q11EdgeS005G019082P08LogP2 q11EdgeS005G019082P08LogP1_exact hBridge19
theorem q11EdgeS005G019082P08LogP3_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P08LogP3 := by
  have hBridge1 : q11EdgeS005G019082P08LogP3 = N3.frac (2201228871709033418838749215359146755929162798754016577964773910681) (915856627667059780668935852596308264325047902686982718981262380556265625) := by simp only [q11EdgeS005G019082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP2 = N3.frac (169216795703520797587772217882882170143181521) (943086790138458981090512272745093121166581500625) := by simp only [q11EdgeS005G019082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (943086790138458981090512272745093121166581500625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (915856627667059780668935852596308264325047902686982718981262380556265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (169216795703520797587772217882882170143181521 : Int) * (13008335623880589189961 : Int) * (915856627667059780668935852596308264325047902686982718981262380556265625 : Int) = (2201228871709033418838749215359146755929162798754016577964773910681 : Int) * 943086790138458981090512272745093121166581500625 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP2 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (2201228871709033418838749215359146755929162798754016577964773910681) (915856627667059780668935852596308264325047902686982718981262380556265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915856627667059780668935852596308264325047902686982718981262380556265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (915856627667059780668935852596308264325047902686982718981262380556265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2201228871709033418838749215359146755929162798754016577964773910681 : Int) * 915856627667059780668935852596308264325047902686982718981262380556265625 = (2201228871709033418838749215359146755929162798754016577964773910681 : Int) * 915856627667059780668935852596308264325047902686982718981262380556265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP2 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 2 q11EdgeS005G019082P08LogP2 q11EdgeS005G019082P08LogP3 q11EdgeS005G019082P08LogP2_exact hBridge19
theorem q11EdgeS005G019082P08LogP4_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P08LogP4 := by
  have hBridge1 : q11EdgeS005G019082P08LogP4 = N3.frac (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441) (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625) := by simp only [q11EdgeS005G019082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP3 = N3.frac (2201228871709033418838749215359146755929162798754016577964773910681) (915856627667059780668935852596308264325047902686982718981262380556265625) := by simp only [q11EdgeS005G019082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (915856627667059780668935852596308264325047902686982718981262380556265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2201228871709033418838749215359146755929162798754016577964773910681 : Int) * (13008335623880589189961 : Int) * (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 : Int) = (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441 : Int) * 915856627667059780668935852596308264325047902686982718981262380556265625 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP3 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441) (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441 : Int) * 889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 = (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441 : Int) * 889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP3 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 3 q11EdgeS005G019082P08LogP3 q11EdgeS005G019082P08LogP4 q11EdgeS005G019082P08LogP3_exact hBridge19
theorem q11EdgeS005G019082P08LogP5_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P08LogP5 := by
  have hBridge1 : q11EdgeS005G019082P08LogP5 = N3.frac (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801) (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625) := by simp only [q11EdgeS005G019082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP4 = N3.frac (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441) (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625) := by simp only [q11EdgeS005G019082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28634323948167094662234604438901180092869750281094036308323420419937837949262087955873441 : Int) * (13008335623880589189961 : Int) * (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 : Int) = (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801 : Int) * 889412693733661772065814726962171554896896609526779426211857649649234441430838797600476875390625 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP4 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801) (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801 : Int) * 863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 = (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801 : Int) * 863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP4 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 4 q11EdgeS005G019082P08LogP4 q11EdgeS005G019082P08LogP5 q11EdgeS005G019082P08LogP4_exact hBridge19
theorem q11EdgeS005G019082P08LogP6_exact : (q11EdgeS005G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P08LogP6 := by
  have hBridge1 : q11EdgeS005G019082P08LogP6 = N3.frac (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761) (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625) := by simp only [q11EdgeS005G019082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P08LogP5 = N3.frac (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801) (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625) := by simp only [q11EdgeS005G019082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge10 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge9.trans hBridge8
  have hInt11 : (863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (372484896280679099181756882945164125199811265975576968074327910739497440470585192493462122090638870722423725801 : Int) * (13008335623880589189961 : Int) * (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 : Int) = (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761 : Int) * 863732287213561172780944535317271996915348345888696245733368208433755353987683957658525629184149029246188175058603515625 * 971126557220251793630025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P08LogP5 * (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761) (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761 : Int) * 838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 = (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761 : Int) * 838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P08LogP5 * (q11EdgeS005G019082P08LogY ^ 2)) = q11EdgeS005G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08LogY ^ 2) 5 q11EdgeS005G019082P08LogP5 q11EdgeS005G019082P08LogP6 q11EdgeS005G019082P08LogP5_exact hBridge19
def q11EdgeS005G019082P08LogPositive : QI := ⟨((506468990623 : Rat) / 1099511627776), ((126617247657 : Rat) / 274877906944)⟩
theorem q11EdgeS005G019082P08LogPositive_exact : logPos q11EdgeS005G019082P08LogArgument q11EdgeS005G019082P08LogK = q11EdgeS005G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P08LogArgument q11EdgeS005G019082P08LogK q11EdgeS005G019082P08LogDown q11EdgeS005G019082P08LogUp q11EdgeS005G019082P08LogY q11EdgeS005G019082P08LogH0 q11EdgeS005G019082P08LogP6 q11EdgeS005G019082P08LogPositive
    q11EdgeS005G019082P08LogDown_exact q11EdgeS005G019082P08LogUp_exact q11EdgeS005G019082P08LogY_exact q11EdgeS005G019082P08LogH0_exact q11EdgeS005G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08LogDown = N3.frac (435701723107) (549755813888) := by simp only [q11EdgeS005G019082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P08LogUp = N3.frac (871403446215) (1099511627776) := by simp only [q11EdgeS005G019082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P08LogY = N3.frac (-114054090781) (985457536995) := by simp only [q11EdgeS005G019082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P08LogH0 = N3.frac (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548) (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125) := by simp only [q11EdgeS005G019082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P08LogP6 = N3.frac (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761) (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625) := by simp only [q11EdgeS005G019082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (435701723107 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985457536995 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-114054090781 : Int) * 1 < (0 : Int) * 985457536995 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P08LogY) = N3.frac (114054090781) (985457536995) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114054090781) (985457536995))
  have hInt18 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-114054090781 : Int) * (7422972612687535269509169127534314911791798858335716154130194521985992829241735621208882706705381264294242421517188555548 : Int) * (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) = (-846620392232340900015738076983681319642143834359913928817813394103779326556751945935359337194156552139032079039342691266365853202988 : Int) * 985457536995 * 7389709568382690033792525468825549306942424737047734546829928005488795806339073859967385938575497250217387719945830078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0) = N3.frac (-846620392232340900015738076983681319642143834359913928817813394103779326556751945935359337194156552139032079039342691266365853202988) (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-846620392232340900015738076983681319642143834359913928817813394103779326556751945935359337194156552139032079039342691266365853202988 : Int) * (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) = (-1693240784464681800031476153967362639284287668719827857635626788207558653113503891870718674388313104278064158078685382532731706405976 : Int) * 1 * 7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) = N3.frac (-1693240784464681800031476153967362639284287668719827857635626788207558653113503891870718674388313104278064158078685382532731706405976) (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (826595240999531692185110757506707979224230807254416413666437518143790623575953891417749854024697407127425813114143357673563617204940305835427632078857421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (114054090781 : Int) * (4845408545645424305606108521784466116879855257058724711755128715781949600948422806761240950698291924727228064227971416604710165883761 : Int) * (826595240999531692185110757506707979224230807254416413666437518143790623575953891417749854024697407127425813114143357673563617204940305835427632078857421875 : Int) = (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 985457536995 * 838793362441679370906591538262536965015412421651094922596033676443199999553273386162671584453578302734817588216200781479886962508806445556640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) = N3.frac (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341) (826595240999531692185110757506707979224230807254416413666437518143790623575953891417749854024697407127425813114143357673563617204940305835427632078857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (985457536995 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-114054090781 : Int) * (-114054090781 : Int) * (971126557220251793630025 : Int) = (13008335623880589189961 : Int) * 985457536995 * 985457536995 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) = N3.frac (13008335623880589189961) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P08LogY ^ 2) = (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogY) := pow_two q11EdgeS005G019082P08LogY
  have hBridge39 : (q11EdgeS005G019082P08LogY ^ 2) = N3.frac (13008335623880589189961) (971126557220251793630025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 971126557220251793630025 - (13008335623880589189961 : Int) * 1) * (971126557220251793630025 : Int) = (958118221596371204440064 : Int) * 1 * 971126557220251793630025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2)) = N3.frac (958118221596371204440064) (971126557220251793630025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (826595240999531692185110757506707979224230807254416413666437518143790623575953891417749854024697407127425813114143357673563617204940305835427632078857421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (971126557220251793630025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (815522916553166387243191729943644506729774949361425682734225427078823350170242589929434579081170460905761784575974890608366779126626571898794803200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (958118221596371204440064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 971126557220251793630025 * (815522916553166387243191729943644506729774949361425682734225427078823350170242589929434579081170460905761784575974890608366779126626571898794803200000000000 : Int) = (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 826595240999531692185110757506707979224230807254416413666437518143790623575953891417749854024697407127425813114143357673563617204940305835427632078857421875 * (958118221596371204440064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))) = N3.frac (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341) (815522916553166387243191729943644506729774949361425682734225427078823350170242589929434579081170460905761784575974890608366779126626571898794803200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (815522916553166387243191729943644506729774949361425682734225427078823350170242589929434579081170460905761784575974890608366779126626571898794803200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * (407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 : Int) = (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 1 * 815522916553166387243191729943644506729774949361425682734225427078823350170242589929434579081170460905761784575974890608366779126626571898794803200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2)))) = N3.frac (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341) (407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G019082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G019082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((871403446215 : Int) * 549755813888 - (435701723107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (871403446214 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (435701723107 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (871403446214 : Int) = (1 : Int) * 1099511627776 * (435701723107 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) / q11EdgeS005G019082P08LogDown) = N3.frac (1) (871403446214) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1693240784464681800031476153967362639284287668719827857635626788207558653113503891870718674388313104278064158078685382532731706405976 : Int) * 407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 - (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375) * (897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000 : Int) = (-208584623462811643444632095636248411253529982710448879555137330103682934877797426377740907428473671067147527217834752196425228021651476239671011388277110467 : Int) * 7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 * 407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) = N3.frac (-208584623462811643444632095636248411253529982710448879555137330103682934877797426377740907428473671067147527217834752196425228021651476239671011388277110467) (897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-208584623462811643444632095636248411253529982710448879555137330103682934877797426377740907428473671067147527217834752196425228021651476239671011388277110467 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000) * (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Int) = (20176783586773646148107108621780105015618773355240206279199264165910658045671540246366630718406944216504202461194687553413558357623053318618574818356664147897323433 : Int) * 897075208208483025967510902938008957402752444297568251007647969786705685187266848922378036989287506996337963033572379669203457039289229088674283520000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogK : Rat) * L2.lo)) = N3.frac (20176783586773646148107108621780105015618773355240206279199264165910658045671540246366630718406944216504202461194687553413558357623053318618574818356664147897323433) (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1693240784464681800031476153967362639284287668719827857635626788207558653113503891870718674388313104278064158078685382532731706405976 : Int) * 407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 + (552638666136076405988862988571743214610233567958715879322607508392134427187738138501117395983157732524478488299947950628906784051900046187707341 : Int) * 7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375) * (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) = (-1042923117301900166568166797249487070519071562830819259280594901173317309204360174490574298095343772624108165973635234239527285194421431949213255925255990833 : Int) * 7282244990366790246293715467349633475347411135644221014263593337442161556383388733872847678057205879056622130820776543609850927734375 * 407761458276583193621595864971822253364887474680712841367112713539411675085121294964717289540585230452880892287987445304183389563313285949397401600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) = N3.frac (-1042923117301900166568166797249487070519071562830819259280594901173317309204360174490574298095343772624108165973635234239527285194421431949213255925255990833) (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (871403446214 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1042923117301900166568166797249487070519071562830819259280594901173317309204360174490574298095343772624108165973635234239527285194421431949213255925255990833 : Int) * 871403446214 + (1 : Int) * 4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000) * (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) = (-1042923117296752865326095633046133294276175758777464551576042245770731293274397784811288610655860370497537978552210153362600279571031186506242017525255990833 : Int) * 4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 * 871403446214 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) / q11EdgeS005G019082P08LogDown)) = N3.frac (-1042923117296752865326095633046133294276175758777464551576042245770731293274397784811288610655860370497537978552210153362600279571031186506242017525255990833) (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1042923117296752865326095633046133294276175758777464551576042245770731293274397784811288610655860370497537978552210153362600279571031186506242017525255990833 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000) * (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Int) = (20176783586942643725270685000453456354694083016270185683365847827718970764124934649944262114036283270047283981916465338125546154033151527509776543955550941329387607 : Int) * 4485376041042415129837554514690044787013762221487841255038239848933528425936334244611890184946437534981689815167861898346017285196446145443371417600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) / q11EdgeS005G019082P08LogDown)) + ((q11EdgeS005G019082P08LogK : Rat) * L2.hi)) = N3.frac (20176783586942643725270685000453456354694083016270185683365847827718970764124934649944262114036283270047283981916465338125546154033151527509776543955550941329387607) (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (506468990623 : Int) * 43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 ≤ (20176783586773646148107108621780105015618773355240206279199264165910658045671540246366630718406944216504202461194687553413558357623053318618574818356664147897323433 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (20176783586773646148107108621780105015618773355240206279199264165910658045671540246366630718406944216504202461194687553413558357623053318618574818356664147897323433 : Int) * 1099511627776 < ((506468990623 : Int)+1) * 43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogK : Rat) * L2.lo))) = N3.frac (506468990623) 1099511627776 := root129_rdn_cert (506468990623 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((506468990628 : Int)-1) * 43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 < (20176783586942643725270685000453456354694083016270185683365847827718970764124934649944262114036283270047283981916465338125546154033151527509776543955550941329387607 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (20176783586942643725270685000453456354694083016270185683365847827718970764124934649944262114036283270047283981916465338125546154033151527509776543955550941329387607 : Int) * 1099511627776 ≤ (506468990628 : Int) * 43802500400804835252319868307519968623181271694217199756232811024741488534534514107537990087367554052555564601248651351035325050746544389095424000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) / q11EdgeS005G019082P08LogDown)) + ((q11EdgeS005G019082P08LogK : Rat) * L2.hi))) = N3.frac (506468990628) 1099511627776 := root129_rup_cert (506468990628 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P08LogPositive.lo = N3.frac (506468990623) (1099511627776) := by simp only [q11EdgeS005G019082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P08LogPositive.hi = N3.frac (126617247657) (274877906944) := by simp only [q11EdgeS005G019082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (506468990623 : Int) * 1099511627776 = (506468990623 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogK : Rat) * L2.lo))) = q11EdgeS005G019082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (506468990628 : Int) * 274877906944 = (126617247657 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P08LogY * q11EdgeS005G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P08LogY) * q11EdgeS005G019082P08LogP6) / ((1 : Rat) - (q11EdgeS005G019082P08LogY ^ 2))))) + ((q11EdgeS005G019082P08LogUp - q11EdgeS005G019082P08LogDown) / q11EdgeS005G019082P08LogDown)) + ((q11EdgeS005G019082P08LogK : Rat) * L2.hi))) = q11EdgeS005G019082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P08LogValue : QI := ⟨((506468990623 : Rat) / 1099511627776), ((126617247657 : Rat) / 274877906944)⟩
theorem q11EdgeS005G019082P08LogValue_exact : logI q11EdgeS005G019082P08LogArgument = q11EdgeS005G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P08LogArgument q11EdgeS005G019082P08LogK q11EdgeS005G019082P08LogPositive q11EdgeS005G019082P08LogValue q11EdgeS005G019082P08LogK_exact q11EdgeS005G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08LogArgument = N3.frac (178969548595309943244103169305782307628641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (178969548595309943244103169305782307628641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P08LogPositive.lo = N3.frac (506468990623) (1099511627776) := by simp only [q11EdgeS005G019082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P08LogPositive.hi = N3.frac (126617247657) (274877906944) := by simp only [q11EdgeS005G019082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P08LogValue.lo = N3.frac (506468990623) (1099511627776) := by simp only [q11EdgeS005G019082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P08LogValue.hi = N3.frac (126617247657) (274877906944) := by simp only [q11EdgeS005G019082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (506468990623 : Int) * 1099511627776 = (506468990623 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P08LogPositive.lo = q11EdgeS005G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (126617247657 : Int) * 274877906944 = (126617247657 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P08LogPositive.hi = q11EdgeS005G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P08AtanMagnitude : Rat := ((270760528632037267121 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P08AtanReduced : Rat := ((270760528632037267121 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P08AtanRatio : Rat := ((107888504796899068484 : Rat) / 2112486398871111801363)
def q11EdgeS005G019082P08AtanDown : Rat := ((28077024683 : Rat) / 549755813888)
def q11EdgeS005G019082P08AtanUp : Rat := ((56154049367 : Rat) / 1099511627776)
def q11EdgeS005G019082P08AtanIndex : Nat := 3
theorem q11EdgeS005G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P08AtanArgument = q11EdgeS005G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P08AtanArgument = N3.frac (-270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-270760528632037267121 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P08AtanArgument) = N3.frac (270760528632037267121) (325051203243750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-270760528632037267121) (325051203243750000000))
  have hBridge8 : q11EdgeS005G019082P08AtanMagnitude = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (270760528632037267121 : Int) * 325051203243750000000 = (270760528632037267121 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P08AtanArgument) = q11EdgeS005G019082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P08AtanMagnitude = q11EdgeS005G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P08AtanMagnitude = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (270760528632037267121 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P08AtanReduced = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (270760528632037267121 : Int) * 325051203243750000000 = (270760528632037267121 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P08AtanMagnitude = q11EdgeS005G019082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P08AtanIndex_exact : atIdx q11EdgeS005G019082P08AtanReduced = q11EdgeS005G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P08AtanReduced = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 325051203243750000000 ≤ (270760528632037267121 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 325051203243750000000 ≤ (270760528632037267121 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 325051203243750000000 ≤ (270760528632037267121 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G019082P08AtanIndex]
theorem q11EdgeS005G019082P08AtanRatio_exact : (q11EdgeS005G019082P08AtanReduced - (q11EdgeS005G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P08AtanReduced * ((q11EdgeS005G019082P08AtanIndex : Rat) / 4)) = q11EdgeS005G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P08AtanReduced = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G019082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G019082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((270760528632037267121 : Int) * 4 - (3 : Int) * 325051203243750000000) * (325051203243750000000 : Int) = (26972126199224767121 : Int) * 325051203243750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P08AtanReduced - ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (26972126199224767121) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (270760528632037267121 : Int) * (3 : Int) * (433401604325000000000 : Int) = (270760528632037267121 : Int) * 325051203243750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P08AtanReduced * ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (270760528632037267121) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 433401604325000000000 + (270760528632037267121 : Int) * 1) * (433401604325000000000 : Int) = (704162132957037267121 : Int) * 1 * 433401604325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P08AtanReduced * ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (704162132957037267121) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2112486398871111801363 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (704162132957037267121 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (26972126199224767121 : Int) * 433401604325000000000 * (2112486398871111801363 : Int) = (107888504796899068484 : Int) * 325051203243750000000 * (704162132957037267121 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P08AtanReduced - ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P08AtanReduced * ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (107888504796899068484) (2112486398871111801363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P08AtanRatio = N3.frac (107888504796899068484) (2112486398871111801363) := by simp only [q11EdgeS005G019082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2112486398871111801363 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2112486398871111801363 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (107888504796899068484 : Int) * 2112486398871111801363 = (107888504796899068484 : Int) * 2112486398871111801363 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P08AtanReduced - ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P08AtanReduced * ((q11EdgeS005G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P08AtanDown_exact : rdn q11EdgeS005G019082P08AtanRatio = q11EdgeS005G019082P08AtanDown := by
  have hBridge1 : q11EdgeS005G019082P08AtanRatio = N3.frac (107888504796899068484) (2112486398871111801363) := by simp only [q11EdgeS005G019082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2112486398871111801363 : Nat) := by decide +kernel
  have hInt3 : (56154049366 : Int) * 2112486398871111801363 ≤ (107888504796899068484 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (107888504796899068484 : Int) * 1099511627776 < ((56154049366 : Int)+1) * 2112486398871111801363 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P08AtanRatio) = N3.frac (56154049366) 1099511627776 := root129_rdn_cert (56154049366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56154049366 : Int) * 549755813888 = (28077024683 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P08AtanRatio) = q11EdgeS005G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P08AtanUp_exact : rup q11EdgeS005G019082P08AtanRatio = q11EdgeS005G019082P08AtanUp := by
  have hBridge1 : q11EdgeS005G019082P08AtanRatio = N3.frac (107888504796899068484) (2112486398871111801363) := by simp only [q11EdgeS005G019082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2112486398871111801363 : Nat) := by decide +kernel
  have hInt3 : ((56154049367 : Int)-1) * 2112486398871111801363 < (107888504796899068484 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (107888504796899068484 : Int) * 1099511627776 ≤ (56154049367 : Int) * 2112486398871111801363 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P08AtanRatio) = N3.frac (56154049367) 1099511627776 := root129_rup_cert (56154049367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P08AtanUp = N3.frac (56154049367) (1099511627776) := by simp only [q11EdgeS005G019082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56154049367 : Int) * 1099511627776 = (56154049367 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P08AtanRatio) = q11EdgeS005G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P08AtanH0 : Rat := ((8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G019082P08AtanH1 : Rat := ((9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G019082P08AtanH2 : Rat := ((19096069009107919349047788040407047019517229558563119299382430165944729037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G019082P08AtanH3 : Rat := ((9024734905366794302130098384628834396266992263055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G019082P08AtanH4 : Rat := ((3317451130104782109187583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P08AtanP1 : Rat := ((788319315049791250489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G019082P08AtanP2 : Rat := ((621447342480572033959442958695258342739121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G019082P08AtanP3 : Rat := ((489898943363797586914238343739102189319441979182005588090680169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G019082P08AtanP4 : Rat := ((386196799476165390518208604787484166533064939183375541552970312268185046541063852641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G019082P08AtanP5 : Rat := ((304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G019082P08AtanP6 : Rat := ((240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G019082P08AtanH6_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 6 0 = q11EdgeS005G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P08AtanH5_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 5 1 = q11EdgeS005G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-788319315049791250489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH6)) = q11EdgeS005G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 5 0 q11EdgeS005G019082P08AtanH6 q11EdgeS005G019082P08AtanH5 q11EdgeS005G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2fbc3cacfb4c3026 : q11EdgeS005G019082P08AtanH4 = N3.frac (3317451130104782109187583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanH4_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 4 2 = q11EdgeS005G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH4 = N3.frac (3317451130104782109187583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2fbc3cacfb4c3026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-788319315049791250489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-788319315049791250489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH5) = N3.frac (-788319315049791250489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-788319315049791250489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317451130104782109187583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH5)) = N3.frac (3317451130104782109187583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317451130104782109187583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317451130104782109187583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH5)) = q11EdgeS005G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 4 1 q11EdgeS005G019082P08AtanH5 q11EdgeS005G019082P08AtanH4 q11EdgeS005G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46074940d169c050 : q11EdgeS005G019082P08AtanH3 = N3.frac (9024734905366794302130098384628834396266992263055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanH3_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 3 3 = q11EdgeS005G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH3 = N3.frac (9024734905366794302130098384628834396266992263055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46074940d169c050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH4 = N3.frac (3317451130104782109187583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2fbc3cacfb4c3026
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-788319315049791250489 : Int) * (3317451130104782109187583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2615210802595357750743073971880969693441478087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH4) = N3.frac (-2615210802595357750743073971880969693441478087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2615210802595357750743073971880969693441478087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024734905366794302130098384628834396266992263055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH4)) = N3.frac (9024734905366794302130098384628834396266992263055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024734905366794302130098384628834396266992263055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024734905366794302130098384628834396266992263055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH4)) = q11EdgeS005G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 3 2 q11EdgeS005G019082P08AtanH4 q11EdgeS005G019082P08AtanH3 q11EdgeS005G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a0a540db0d39b347 : q11EdgeS005G019082P08AtanH2 = N3.frac (19096069009107919349047788040407047019517229558563119299382430165944729037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanH2_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 2 4 = q11EdgeS005G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH2 = N3.frac (19096069009107919349047788040407047019517229558563119299382430165944729037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0a540db0d39b347
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH3 = N3.frac (9024734905366794302130098384628834396266992263055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46074940d169c050
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-788319315049791250489 : Int) * (9024734905366794302130098384628834396266992263055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7114372839104693944271041964973506935448902458638446305617396485383895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH3) = N3.frac (-7114372839104693944271041964973506935448902458638446305617396485383895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7114372839104693944271041964973506935448902458638446305617396485383895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19096069009107919349047788040407047019517229558563119299382430165944729037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH3)) = N3.frac (19096069009107919349047788040407047019517229558563119299382430165944729037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19096069009107919349047788040407047019517229558563119299382430165944729037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19096069009107919349047788040407047019517229558563119299382430165944729037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH3)) = q11EdgeS005G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 2 3 q11EdgeS005G019082P08AtanH3 q11EdgeS005G019082P08AtanH2 q11EdgeS005G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_217e31861af6ffd1 : q11EdgeS005G019082P08AtanH1 = N3.frac (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanH1_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 1 5 = q11EdgeS005G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH1 = N3.frac (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_217e31861af6ffd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH2 = N3.frac (19096069009107919349047788040407047019517229558563119299382430165944729037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0a540db0d39b347
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-788319315049791250489 : Int) * (19096069009107919349047788040407047019517229558563119299382430165944729037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15053800041403500897704320605020923865549899767973813839154168439405625885706553495810498749093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH2) = N3.frac (-15053800041403500897704320605020923865549899767973813839154168439405625885706553495810498749093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15053800041403500897704320605020923865549899767973813839154168439405625885706553495810498749093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH2)) = N3.frac (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH2)) = q11EdgeS005G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 1 4 q11EdgeS005G019082P08AtanH2 q11EdgeS005G019082P08AtanH1 q11EdgeS005G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c73b7bb5b5d6e378 : q11EdgeS005G019082P08AtanH0 = N3.frac (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanH0_exact : hsum (-q11EdgeS005G019082P08AtanDown ^ 2) 0 6 = q11EdgeS005G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge8 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (-788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P08AtanH0 = N3.frac (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c73b7bb5b5d6e378
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P08AtanH1 = N3.frac (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_217e31861af6ffd1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-788319315049791250489 : Int) * (9621918959679890034907960017777138030689620894458330675570349960602249777538667803053100479421787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7585144563759450908700248825245538466318829293792673617577528489892358419917922888485747413029130968854881186401003843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH1) = N3.frac (-7585144563759450908700248825245538466318829293792673617577528489892358419917922888485747413029130968854881186401003843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7585144563759450908700248825245538466318829293792673617577528489892358419917922888485747413029130968854881186401003843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH1)) = N3.frac (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P08AtanDown ^ 2)) * q11EdgeS005G019082P08AtanH1)) = q11EdgeS005G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P08AtanDown ^ 2) 0 5 q11EdgeS005G019082P08AtanH1 q11EdgeS005G019082P08AtanH0 q11EdgeS005G019082P08AtanH1_exact hBridge33
theorem q11EdgeS005G019082P08AtanP0_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9093062dfcea1c4f : q11EdgeS005G019082P08AtanP1 = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP1_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP1 = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9093062dfcea1c4f
  have hBridge2 : q11EdgeS005G019082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP0 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788319315049791250489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (788319315049791250489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP0 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 0 q11EdgeS005G019082P08AtanP0 q11EdgeS005G019082P08AtanP1 q11EdgeS005G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f9f1b43b0d5a8cc : q11EdgeS005G019082P08AtanP2 = N3.frac (621447342480572033959442958695258342739121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP2_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP2 = N3.frac (621447342480572033959442958695258342739121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f9f1b43b0d5a8cc
  have hBridge2 : q11EdgeS005G019082P08AtanP1 = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9093062dfcea1c4f
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788319315049791250489 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (621447342480572033959442958695258342739121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP1 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (621447342480572033959442958695258342739121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (621447342480572033959442958695258342739121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (621447342480572033959442958695258342739121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP1 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 1 q11EdgeS005G019082P08AtanP1 q11EdgeS005G019082P08AtanP2 q11EdgeS005G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a9175749480f1f5 : q11EdgeS005G019082P08AtanP3 = N3.frac (489898943363797586914238343739102189319441979182005588090680169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP3_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP3 = N3.frac (489898943363797586914238343739102189319441979182005588090680169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a9175749480f1f5
  have hBridge2 : q11EdgeS005G019082P08AtanP2 = N3.frac (621447342480572033959442958695258342739121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f9f1b43b0d5a8cc
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (621447342480572033959442958695258342739121 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (489898943363797586914238343739102189319441979182005588090680169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP2 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (489898943363797586914238343739102189319441979182005588090680169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489898943363797586914238343739102189319441979182005588090680169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (489898943363797586914238343739102189319441979182005588090680169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP2 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 2 q11EdgeS005G019082P08AtanP2 q11EdgeS005G019082P08AtanP3 q11EdgeS005G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e1efe390eaac3f3e : q11EdgeS005G019082P08AtanP4 = N3.frac (386196799476165390518208604787484166533064939183375541552970312268185046541063852641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP4_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP4 = N3.frac (386196799476165390518208604787484166533064939183375541552970312268185046541063852641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e1efe390eaac3f3e
  have hBridge2 : q11EdgeS005G019082P08AtanP3 = N3.frac (489898943363797586914238343739102189319441979182005588090680169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a9175749480f1f5
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489898943363797586914238343739102189319441979182005588090680169 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (386196799476165390518208604787484166533064939183375541552970312268185046541063852641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP3 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (386196799476165390518208604787484166533064939183375541552970312268185046541063852641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386196799476165390518208604787484166533064939183375541552970312268185046541063852641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (386196799476165390518208604787484166533064939183375541552970312268185046541063852641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP3 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 3 q11EdgeS005G019082P08AtanP3 q11EdgeS005G019082P08AtanP4 q11EdgeS005G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_851db93597181b19 : q11EdgeS005G019082P08AtanP5 = N3.frac (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP5_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP5 = N3.frac (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_851db93597181b19
  have hBridge2 : q11EdgeS005G019082P08AtanP4 = N3.frac (386196799476165390518208604787484166533064939183375541552970312268185046541063852641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e1efe390eaac3f3e
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386196799476165390518208604787484166533064939183375541552970312268185046541063852641 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP4 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP4 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 4 q11EdgeS005G019082P08AtanP4 q11EdgeS005G019082P08AtanP5 q11EdgeS005G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30a6ef502f489a34 : q11EdgeS005G019082P08AtanP6 = N3.frac (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanP6_exact : (q11EdgeS005G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P08AtanP6 = N3.frac (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_30a6ef502f489a34
  have hBridge2 : q11EdgeS005G019082P08AtanP5 = N3.frac (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_851db93597181b19
  have hBridge3 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28077024683 : Int) * (28077024683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (788319315049791250489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P08AtanDown ^ 2) = (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanDown) := pow_two q11EdgeS005G019082P08AtanDown
  have hBridge10 : (q11EdgeS005G019082P08AtanDown ^ 2) = N3.frac (788319315049791250489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304446396437472281060789557297659868891220506455524493392574595476611705062620327082944294226391415191449 : Int) * (788319315049791250489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P08AtanP5 * (q11EdgeS005G019082P08AtanDown ^ 2)) = N3.frac (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P08AtanP5 * (q11EdgeS005G019082P08AtanDown ^ 2)) = q11EdgeS005G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P08AtanDown ^ 2) 5 q11EdgeS005G019082P08AtanP5 q11EdgeS005G019082P08AtanP6 q11EdgeS005G019082P08AtanP5_exact hBridge19
def q11EdgeS005G019082P08AtanSeries : QI := ⟨((963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997 : Rat) / (45045 * 2 ^ 507)), ((963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G019082P08AtanShifted : QI := ⟨((1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G019082P08AtanPositive : QI := ⟨((1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G019082P08AtanValue : QI := ⟨((-381821127239 : Rat) / 549755813888), ((-190910563619 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1a0c3be482b57cb3 : q11EdgeS005G019082P08AtanSeries.lo = N3.frac (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1b4308f11c48b61 : q11EdgeS005G019082P08AtanSeries.hi = N3.frac (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanSeries_exact : atser q11EdgeS005G019082P08AtanRatio = q11EdgeS005G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P08AtanRatio q11EdgeS005G019082P08AtanDown q11EdgeS005G019082P08AtanUp q11EdgeS005G019082P08AtanH0 q11EdgeS005G019082P08AtanP6 q11EdgeS005G019082P08AtanSeries
    q11EdgeS005G019082P08AtanDown_exact q11EdgeS005G019082P08AtanUp_exact q11EdgeS005G019082P08AtanH0_exact q11EdgeS005G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08AtanDown = N3.frac (28077024683) (549755813888) := by simp only [q11EdgeS005G019082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P08AtanUp = N3.frac (56154049367) (1099511627776) := by simp only [q11EdgeS005G019082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P08AtanH0 = N3.frac (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c73b7bb5b5d6e378
  have hBridge7 : q11EdgeS005G019082P08AtanP6 = N3.frac (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_30a6ef502f489a34
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (28077024683 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28077024683 : Int) * (8730203749548680259206299683782602258948164151324624779466636016835638901627303502298741937270249761536422941944038512317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (245118146163697445747810114210659218430459162494277237078798171019671036995064809300774124612584040196233010944490245315027008520511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) = N3.frac (245118146163697445747810114210659218430459162494277237078798171019671036995064809300774124612584040196233010944490245315027008520511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28077024683 : Int) * (240000974708965355722820676740336462430839959628457805526816892780909144951940708098864912344197325379063240965791637049868561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) = N3.frac (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat)) = N3.frac (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((245118146163697445747810114210659218430459162494277237078798171019671036995064809300774124612584040196233010944490245315027008520511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) - ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat))) = N3.frac (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((245118146163697445747810114210659218430459162494277237078798171019671036995064809300774124612584040196233010944490245315027008520511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6738513290847679034021511447221190837395595726910933315000451717030950573996064110044328148170659696490540948014508552084136889102691163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963071381198440844639635475584013277267384312760614695520051058992755523931676480447258415796604766198381219466654638686779324253051516043709310700731601587 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) + ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat))) = N3.frac (963071381198440844639635475584013277267384312760614695520051058992755523931676480447258415796604766198381219466654638686779324253051516043709310700731601587) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((56154049367 : Int) * 549755813888 - (28077024683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082P08AtanUp - q11EdgeS005G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((963071381198440844639635475584013277267384312760614695520051058992755523931676480447258415796604766198381219466654638686779324253051516043709310700731601587 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) + ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P08AtanUp - q11EdgeS005G019082P08AtanDown)) = N3.frac (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082P08AtanSeries.lo = N3.frac (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0c3be482b57cb3
  have hBridge52 : q11EdgeS005G019082P08AtanSeries.hi = N3.frac (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1b4308f11c48b61
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) - ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat))) = q11EdgeS005G019082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanH0) + ((q11EdgeS005G019082P08AtanDown * q11EdgeS005G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P08AtanUp - q11EdgeS005G019082P08AtanDown)) = q11EdgeS005G019082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9cd3b6c1367b91dc : q11EdgeS005G019082P08AtanShifted.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9b36dd815e73271 : q11EdgeS005G019082P08AtanShifted.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanShifted_exact : atanS q11EdgeS005G019082P08AtanReduced = q11EdgeS005G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P08AtanReduced q11EdgeS005G019082P08AtanRatio q11EdgeS005G019082P08AtanIndex q11EdgeS005G019082P08AtanSeries q11EdgeS005G019082P08AtanShifted
    q11EdgeS005G019082P08AtanIndex_exact q11EdgeS005G019082P08AtanRatio_exact q11EdgeS005G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P08AtanSeries.lo = N3.frac (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0c3be482b57cb3
  have hBridge9 : q11EdgeS005G019082P08AtanSeries.hi = N3.frac (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1b4308f11c48b61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (963071381198440797941738370009597571498309983517762192368572671499987650978546081422770938003880483591187152643982942007330554512507250100640669219081841997 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G019082P08AtanSeries.lo) = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (963071381215606269865341514410012306468560237594897606083569567963757809728346996801645176338391776502640862513638818876276853712075619323063990975587783347 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G019082P08AtanSeries.hi) = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P08AtanShifted.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cd3b6c1367b91dc
  have hBridge21 : q11EdgeS005G019082P08AtanShifted.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9b36dd815e73271
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G019082P08AtanSeries.lo) = q11EdgeS005G019082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G019082P08AtanSeries.hi) = q11EdgeS005G019082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32fa899876a2f797 : q11EdgeS005G019082P08AtanPositive.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0838431a333748ff : q11EdgeS005G019082P08AtanPositive.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P08AtanPositive_exact : atanP q11EdgeS005G019082P08AtanMagnitude = q11EdgeS005G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P08AtanMagnitude q11EdgeS005G019082P08AtanReduced q11EdgeS005G019082P08AtanShifted q11EdgeS005G019082P08AtanPositive
    q11EdgeS005G019082P08AtanReduced_exact q11EdgeS005G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08AtanMagnitude = N3.frac (270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (270760528632037267121 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P08AtanShifted.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cd3b6c1367b91dc
  have hBridge10 : q11EdgeS005G019082P08AtanShifted.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9b36dd815e73271
  have hBridge11 : q11EdgeS005G019082P08AtanPositive.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32fa899876a2f797
  have hBridge12 : q11EdgeS005G019082P08AtanPositive.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0838431a333748ff
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P08AtanShifted.lo = q11EdgeS005G019082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P08AtanShifted.hi = q11EdgeS005G019082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P08AtanValue_exact : atanI q11EdgeS005G019082P08AtanArgument = q11EdgeS005G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P08AtanArgument q11EdgeS005G019082P08AtanMagnitude q11EdgeS005G019082P08AtanPositive q11EdgeS005G019082P08AtanValue
    q11EdgeS005G019082P08AtanMagnitude_exact q11EdgeS005G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08AtanArgument = N3.frac (-270760528632037267121) (325051203243750000000) := by simp only [q11EdgeS005G019082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-270760528632037267121 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P08AtanPositive.lo = N3.frac (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32fa899876a2f797
  have hBridge10 : q11EdgeS005G019082P08AtanPositive.hi = N3.frac (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0838431a333748ff
  have hBridge11 : (-q11EdgeS005G019082P08AtanPositive.hi) = N3.frac (-1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-763642254478 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1789552383643591134583809925896026207149688598324453937819707754330769098209024073890106409539358236961256409060489331797677775758368074694013321494676368767389514829135872 rfl
  have hInt14 : (-1250099565354788302128167557681675698414487324196505305137110435445577731862503999706126427420790631854773659515628346444951730934680782902696193686315827402099832062260803 : Int) * 1099511627776 < ((-763642254478 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10372908503402402217265878469198448753615124380744468458061528822189237472721108296379202140577709802191963577766813204888036266893247694746243022699631232610485170864127 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P08AtanPositive.hi)) = N3.frac (-763642254478) 1099511627776 := root129_rdn_cert (-763642254478 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P08AtanPositive.lo) = N3.frac (-1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-763642254476 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1789557282252045459907395448660016810730595920601085065989077499164446308680804098543815613405779291913245521540751448762199429912088279396713464490499710235378492425371647 rfl
  have hInt19 : (-1250099565353151275156114341793480851887511930643389831217920837122979902044692787412750629888473517094087026096859951781896254211253612151368161550771246416663281970399677 : Int) * 1099511627776 ≤ (-763642254476 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10368009894948076893680355705207845172707802104113340288691783988512027000941083642669998274156654850202851097504696240366382113173042992046100026876289764621507574628352 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P08AtanPositive.lo)) = N3.frac (-763642254476) 1099511627776 := root129_rup_cert (-763642254476 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P08AtanValue.lo = N3.frac (-381821127239) (549755813888) := by simp only [q11EdgeS005G019082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P08AtanValue.hi = N3.frac (-190910563619) (274877906944) := by simp only [q11EdgeS005G019082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-763642254478 : Int) * 549755813888 = (-381821127239 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P08AtanPositive.hi)) = q11EdgeS005G019082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-763642254476 : Int) * 274877906944 = (-190910563619 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P08AtanPositive.lo)) = q11EdgeS005G019082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P08 : EV := ⟨⟨((-28397717539 : Rat) / 549755813888), ((-56795435073 : Rat) / 1099511627776)⟩, ⟨((506468990623 : Rat) / 2199023255552), ((126617247657 : Rat) / 549755813888)⟩, ⟨((-381821127239 : Rat) / 549755813888), ((-190910563619 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G019082P08AtU_exact : edge q11EdgeS005G019082P08U q11EdgeS005G019082Y = q11EdgeS005G019082P08 := by
  refine q11Edge082_exact q11EdgeS005G019082P08U q11EdgeS005G019082Y q11EdgeS005G019082P08LogArgument q11EdgeS005G019082P08AtanArgument q11EdgeS005G019082P08LogValue q11EdgeS005G019082P08AtanValue q11EdgeS005G019082P08
    q11EdgeS005G019082P08LogArgument_exact q11EdgeS005G019082P08AtanArgument_exact q11EdgeS005G019082P08LogValue_exact q11EdgeS005G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P08U = N3.frac (-270760528632037267121) (336019785482100605000) := by simp only [q11EdgeS005G019082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-270760528632037267121 : Int) * 1 < (0 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P08LogValue.lo = N3.frac (506468990623) (1099511627776) := by simp only [q11EdgeS005G019082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P08LogValue.hi = N3.frac (126617247657) (274877906944) := by simp only [q11EdgeS005G019082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (506468990623 : Int) * (2199023255552 : Int) = (506468990623 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) = N3.frac (506468990623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (126617247657 : Int) * (549755813888 : Int) = (126617247657 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) = N3.frac (126617247657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P08AtanValue.lo = N3.frac (-381821127239) (549755813888) := by simp only [q11EdgeS005G019082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P08AtanValue.hi = N3.frac (-190910563619) (274877906944) := by simp only [q11EdgeS005G019082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((126617247657 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-423138566231 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-423138566231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-270760528632037267121 : Int) * (-423138566231 : Int) * (184728830650183384557672202240000 : Int) = (114569221877307872982139497190951 : Int) * 336019785482100605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (114569221877307872982139497190951) (184728830650183384557672202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-381821127239 : Int) * (2309110383127292306970902528 : Int) = (-1551392710411523978518828125 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.lo) = N3.frac (-1551392710411523978518828125) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184728830650183384557672202240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((114569221877307872982139497190951 : Int) * 2309110383127292306970902528 + (-1551392710411523978518828125 : Int) * 184728830650183384557672202240000) * (184728830650183384557672202240000 : Int) = (-9542194955614045299366752809049 : Int) * 184728830650183384557672202240000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.lo)) = N3.frac (-9542194955614045299366752809049) (184728830650183384557672202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((506468990623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1692554264929 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1692554264929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-270760528632037267121 : Int) * (-1692554264929 : Int) * (738915322600733538230688808960000 : Int) = (458276887510585294571718175099409 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (458276887510585294571718175099409) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-190910563619 : Int) * (1154555191563646153485451264 : Int) = (-775696355203730419239140625 : Int) * 67203957096420121 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.hi) = N3.frac (-775696355203730419239140625) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((458276887510585294571718175099409 : Int) * 1154555191563646153485451264 + (-775696355203730419239140625 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (-38168779819802173741331824900591 : Int) * 738915322600733538230688808960000 * 1154555191563646153485451264 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.hi)) = N3.frac (-38168779819802173741331824900591) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184728830650183384557672202240000 : Nat) := by decide +kernel
  have hInt79 : (-56795435078 : Int) * 184728830650183384557672202240000 ≤ (-9542194955614045299366752809049 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-9542194955614045299366752809049 : Int) * 1099511627776 < ((-56795435078 : Int)+1) * 184728830650183384557672202240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.lo))) = N3.frac (-56795435078) 1099511627776 := root129_rdn_cert (-56795435078 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt83 : ((-56795435073 : Int)-1) * 738915322600733538230688808960000 < (-38168779819802173741331824900591 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-38168779819802173741331824900591 : Int) * 1099511627776 ≤ (-56795435073 : Int) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.hi))) = N3.frac (-56795435073) 1099511627776 := root129_rup_cert (-56795435073 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P08.g.lo = N3.frac (-28397717539) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-56795435078 : Int) * 549755813888 = (-28397717539 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.lo))) = q11EdgeS005G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P08.g.hi = N3.frac (-56795435073) (1099511627776) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-56795435073 : Int) * 1099511627776 = (-56795435073 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P08AtanValue.hi))) = q11EdgeS005G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P08.l.lo = N3.frac (506468990623) (2199023255552) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (506468990623 : Int) * 2199023255552 = (506468990623 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.lo) = q11EdgeS005G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P08.l.hi = N3.frac (126617247657) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (126617247657 : Int) * 549755813888 = (126617247657 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P08LogValue.hi) = q11EdgeS005G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P08.a.lo = N3.frac (-381821127239) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-381821127239 : Int) * 549755813888 = (-381821127239 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P08AtanValue.lo = q11EdgeS005G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P08.a.hi = N3.frac (-190910563619) (274877906944) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-190910563619 : Int) * 274877906944 = (-190910563619 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P08AtanValue.hi = q11EdgeS005G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P08_exact : edge (q11EdgeS005G019082X - pinnedEdge 8) q11EdgeS005G019082Y = q11EdgeS005G019082P08 := by
  rw [q11EdgeS005G019082P08U_exact]
  exact q11EdgeS005G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
