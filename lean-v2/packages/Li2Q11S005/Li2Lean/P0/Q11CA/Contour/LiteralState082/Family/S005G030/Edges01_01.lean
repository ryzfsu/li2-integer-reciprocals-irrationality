/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G030.Coordinates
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

def q11EdgeS005G030082P01U : Rat := ((-4550527749851024821457 : Rat) / 11706783605961585722500)
def q11EdgeS005G030082P01LogArgument : Rat := ((57028541182178700936581347717321918727602849 : Rat) / 137048782396810947967854806326715847006250000)
def q11EdgeS005G030082P01AtanArgument : Rat := ((-4550527749851024821457 : Rat) / 6026710411162500000000)
theorem q11EdgeS005G030082P01U_exact : q11EdgeS005G030082X - pinnedEdge 1 = q11EdgeS005G030082P01U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (12 : Int) * 23413567211923171445000) * (11706783605961585722500 : Int) = (-4550527749851024821457 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 1) = N3.frac (-4550527749851024821457) (11706783605961585722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P01U = N3.frac (-4550527749851024821457) (11706783605961585722500) := by simp only [q11EdgeS005G030082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4550527749851024821457 : Int) * 11706783605961585722500 = (-4550527749851024821457 : Int) * 11706783605961585722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 1) = q11EdgeS005G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P01LogArgument_exact : q11EdgeS005G030082P01U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P01LogArgument := by
  have hBridge1 : q11EdgeS005G030082P01U = N3.frac (-4550527749851024821457) (11706783605961585722500) := by simp only [q11EdgeS005G030082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4550527749851024821457 : Int) * (-4550527749851024821457 : Int) * (137048782396810947967854806326715847006250000 : Int) = (20707302802164231131979941467321918727602849 : Int) * 11706783605961585722500 * 11706783605961585722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01U * q11EdgeS005G030082P01U) = N3.frac (20707302802164231131979941467321918727602849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01U ^ 2) = (q11EdgeS005G030082P01U * q11EdgeS005G030082P01U) := pow_two q11EdgeS005G030082P01U
  have hBridge8 : (q11EdgeS005G030082P01U ^ 2) = N3.frac (20707302802164231131979941467321918727602849) (137048782396810947967854806326715847006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((20707302802164231131979941467321918727602849 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 137048782396810947967854806326715847006250000) * (137048782396810947967854806326715847006250000 : Int) = (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P01U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P01LogArgument = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 = (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P01U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P01AtanArgument_exact : q11EdgeS005G030082P01U / q11EdgeS005G030082Y = q11EdgeS005G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P01U = N3.frac (-4550527749851024821457) (11706783605961585722500) := by simp only [q11EdgeS005G030082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4550527749851024821457 : Int) * 4682713442384634289 * (6026710411162500000000 : Int) = (-4550527749851024821457 : Int) * 11706783605961585722500 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01U / q11EdgeS005G030082Y) = N3.frac (-4550527749851024821457) (6026710411162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P01AtanArgument = N3.frac (-4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4550527749851024821457 : Int) * 6026710411162500000000 = (-4550527749851024821457 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P01U / q11EdgeS005G030082Y) = q11EdgeS005G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P01LogK : Int := -1
def q11EdgeS005G030082P01LogDown : Rat := ((915054377693 : Rat) / 1099511627776)
def q11EdgeS005G030082P01LogUp : Rat := ((457527188847 : Rat) / 549755813888)
def q11EdgeS005G030082P01LogY : Rat := ((-184457250083 : Rat) / 2014566005469)
theorem q11EdgeS005G030082P01LogK_exact : logRed q11EdgeS005G030082P01LogArgument = q11EdgeS005G030082P01LogK := by
  have hBridge1 : q11EdgeS005G030082P01LogArgument = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137048782396810947967854806326715847006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (54680219248371198893884500838968268932649649 : Int) * 57028541182178700936581347717321918727602849 + (-22753453775513873933810934196621341681285877 : Int) * 137048782396810947967854806326715847006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P01LogArgument.num = (57028541182178700936581347717321918727602849 : Int) ∧ q11EdgeS005G030082P01LogArgument.den = (137048782396810947967854806326715847006250000 : Nat) := N3.canonical hInt2 (54680219248371198893884500838968268932649649) (-22753453775513873933810934196621341681285877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 57028541182178700936581347717321918727602849 := by decide +kernel
  have hInt6 : (57028541182178700936581347717321918727602849 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 57028541182178700936581347717321918727602849 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 137048782396810947967854806326715847006250000 := by decide +kernel
  have hInt9 : (137048782396810947967854806326715847006250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 137048782396810947967854806326715847006250000 = 146 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68524391198405473983927403163357923503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (57028541182178700936581347717321918727602849 : Int) * 2 * (68524391198405473983927403163357923503125000 : Int) = (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P01LogArgument / pow2z (-1 : Int)) = N3.frac (57028541182178700936581347717321918727602849) (68524391198405473983927403163357923503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (68524391198405473983927403163357923503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (57028541182178700936581347717321918727602849 : Int) * 3 ≤ (4 : Int) * 68524391198405473983927403163357923503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (68524391198405473983927403163357923503125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 68524391198405473983927403163357923503125000 ≤ (57028541182178700936581347717321918727602849 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (145 : Int) - 146 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57028541182178700936581347717321918727602849 : Int) - (Nat.log2 137048782396810947967854806326715847006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G030082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G030082P01LogDown_exact : rdn (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK) = q11EdgeS005G030082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G030082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G030082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082P01LogArgument = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68524391198405473983927403163357923503125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (57028541182178700936581347717321918727602849 : Int) * 2 * (68524391198405473983927403163357923503125000 : Int) = (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK) = N3.frac (57028541182178700936581347717321918727602849) (68524391198405473983927403163357923503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (68524391198405473983927403163357923503125000 : Nat) := by decide +kernel
  have hInt18 : (915054377693 : Int) * 68524391198405473983927403163357923503125000 ≤ (57028541182178700936581347717321918727602849 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (57028541182178700936581347717321918727602849 : Int) * 1099511627776 < ((915054377693 : Int)+1) * 68524391198405473983927403163357923503125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK)) = N3.frac (915054377693) 1099511627776 := root129_rdn_cert (915054377693 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P01LogDown = N3.frac (915054377693) (1099511627776) := by simp only [q11EdgeS005G030082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (915054377693 : Int) * 1099511627776 = (915054377693 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK)) = q11EdgeS005G030082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G030082P01LogUp_exact : rup (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK) = q11EdgeS005G030082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G030082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G030082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G030082P01LogArgument = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68524391198405473983927403163357923503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (57028541182178700936581347717321918727602849 : Int) * 2 * (68524391198405473983927403163357923503125000 : Int) = (57028541182178700936581347717321918727602849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK) = N3.frac (57028541182178700936581347717321918727602849) (68524391198405473983927403163357923503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (68524391198405473983927403163357923503125000 : Nat) := by decide +kernel
  have hInt25 : ((915054377694 : Int)-1) * 68524391198405473983927403163357923503125000 < (57028541182178700936581347717321918727602849 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (57028541182178700936581347717321918727602849 : Int) * 1099511627776 ≤ (915054377694 : Int) * 68524391198405473983927403163357923503125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK)) = N3.frac (915054377694) 1099511627776 := root129_rup_cert (915054377694 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G030082P01LogUp = N3.frac (457527188847) (549755813888) := by simp only [q11EdgeS005G030082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (915054377694 : Int) * 549755813888 = (457527188847 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G030082P01LogArgument / pow2z q11EdgeS005G030082P01LogK)) = q11EdgeS005G030082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G030082P01LogY_exact : logCoordinate q11EdgeS005G030082P01LogDown = q11EdgeS005G030082P01LogY := by
  have hBridge1 : q11EdgeS005G030082P01LogDown = N3.frac (915054377693) (1099511627776) := by simp only [q11EdgeS005G030082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((915054377693 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-184457250083 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P01LogDown - (1 : Rat)) = N3.frac (-184457250083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((915054377693 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2014566005469 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P01LogDown + (1 : Rat)) = N3.frac (2014566005469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-184457250083 : Int) * 1099511627776 * (2014566005469 : Int) = (-184457250083 : Int) * 1099511627776 * (2014566005469 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P01LogDown - (1 : Rat)) / (q11EdgeS005G030082P01LogDown + (1 : Rat))) = N3.frac (-184457250083) (2014566005469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P01LogDown = ((q11EdgeS005G030082P01LogDown - (1 : Rat)) / (q11EdgeS005G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P01LogDown = N3.frac (-184457250083) (2014566005469) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-184457250083 : Int) * 2014566005469 = (-184457250083 : Int) * 2014566005469 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P01LogDown = q11EdgeS005G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P01LogH0 : Rat := ((141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764 : Rat) / 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795)
def q11EdgeS005G030082P01LogH1 : Rat := ((11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721 : Rat) / 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595)
def q11EdgeS005G030082P01LogH2 : Rat := ((1726109572734775951616671921785438354372387813515124596775355430213136764704 : Rat) / 8578838303185517691824169847324610608042064742094724709654329038574519737395)
def q11EdgeS005G030082P01LogH3 : Rat := ((60791012686483462665011080805228774063252979261005 : Rat) / 422761544024647154310829584364052688594126204219039)
def q11EdgeS005G030082P01LogH4 : Rat := ((1664794755121414590687836 : Rat) / 14881079364768184105669857)
def q11EdgeS005G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P01LogP1 : Rat := ((34024477108182403506889 : Rat) / 4058476190391322937909961)
def q11EdgeS005G030082P01LogP2 : Rat := ((1157665042485228411553160672633349405470458321 : Rat) / 16471228987973265752369983806391663191978943021521)
def q11EdgeS005G030082P01LogP3 : Rat := ((39388947736981663680593826869306754393735420135184490466640510873369 : Rat) / 66848090674172865131097427381750212530197907081257595140163602897983270681)
def q11EdgeS005G030082P01LogP4 : Rat := ((1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041 : Rat) / 271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441)
def q11EdgeS005G030082P01LogP5 : Rat := ((45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449 : Rat) / 1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801)
def q11EdgeS005G030082P01LogP6 : Rat := ((1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161 : Rat) / 4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761)
theorem q11EdgeS005G030082P01LogH6_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 6 0 = q11EdgeS005G030082P01LogH6 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P01LogH5_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 5 1 = q11EdgeS005G030082P01LogH5 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4058476190391322937909961 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH6)) = q11EdgeS005G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 5 0 q11EdgeS005G030082P01LogH6 q11EdgeS005G030082P01LogH5 q11EdgeS005G030082P01LogH6_exact hBridge32
theorem q11EdgeS005G030082P01LogH4_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 4 2 = q11EdgeS005G030082P01LogH4 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH4 = N3.frac (1664794755121414590687836) (14881079364768184105669857) := by simp only [q11EdgeS005G030082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44643238094304552317009571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (1 : Int) * (44643238094304552317009571 : Int) = (34024477108182403506889 : Int) * 4058476190391322937909961 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH5) = N3.frac (34024477108182403506889) (44643238094304552317009571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44643238094304552317009571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14881079364768184105669857 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44643238094304552317009571 + (34024477108182403506889 : Int) * 9) * (14881079364768184105669857 : Int) = (1664794755121414590687836 : Int) * 9 * 44643238094304552317009571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH5)) = N3.frac (1664794755121414590687836) (14881079364768184105669857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14881079364768184105669857 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14881079364768184105669857 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1664794755121414590687836 : Int) * 14881079364768184105669857 = (1664794755121414590687836 : Int) * 14881079364768184105669857 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH5)) = q11EdgeS005G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 4 1 q11EdgeS005G030082P01LogH5 q11EdgeS005G030082P01LogH4 q11EdgeS005G030082P01LogH5_exact hBridge32
theorem q11EdgeS005G030082P01LogH3_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 3 3 = q11EdgeS005G030082P01LogH3 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH3 = N3.frac (60791012686483462665011080805228774063252979261005) (422761544024647154310829584364052688594126204219039) := by simp only [q11EdgeS005G030082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH4 = N3.frac (1664794755121414590687836) (14881079364768184105669857) := by simp only [q11EdgeS005G030082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14881079364768184105669857 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60394506289235307758689940623436098370589457745577 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (1664794755121414590687836 : Int) * (60394506289235307758689940623436098370589457745577 : Int) = (56643771035450700903020025970382241809074502204 : Int) * 4058476190391322937909961 * 14881079364768184105669857 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH4) = N3.frac (56643771035450700903020025970382241809074502204) (60394506289235307758689940623436098370589457745577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60394506289235307758689940623436098370589457745577 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (422761544024647154310829584364052688594126204219039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60394506289235307758689940623436098370589457745577 + (56643771035450700903020025970382241809074502204 : Int) * 7) * (422761544024647154310829584364052688594126204219039 : Int) = (60791012686483462665011080805228774063252979261005 : Int) * 7 * 60394506289235307758689940623436098370589457745577 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH4)) = N3.frac (60791012686483462665011080805228774063252979261005) (422761544024647154310829584364052688594126204219039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422761544024647154310829584364052688594126204219039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (422761544024647154310829584364052688594126204219039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60791012686483462665011080805228774063252979261005 : Int) * 422761544024647154310829584364052688594126204219039 = (60791012686483462665011080805228774063252979261005 : Int) * 422761544024647154310829584364052688594126204219039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH4)) = q11EdgeS005G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 3 2 q11EdgeS005G030082P01LogH4 q11EdgeS005G030082P01LogH3 q11EdgeS005G030082P01LogH4_exact hBridge32
theorem q11EdgeS005G030082P01LogH2_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 2 4 = q11EdgeS005G030082P01LogH2 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH2 = N3.frac (1726109572734775951616671921785438354372387813515124596775355430213136764704) (8578838303185517691824169847324610608042064742094724709654329038574519737395) := by simp only [q11EdgeS005G030082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH3 = N3.frac (60791012686483462665011080805228774063252979261005) (422761544024647154310829584364052688594126204219039) := by simp only [q11EdgeS005G030082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422761544024647154310829584364052688594126204219039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1715767660637103538364833969464922121608412948418944941930865807714903947479 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (60791012686483462665011080805228774063252979261005 : Int) * (1715767660637103538364833969464922121608412948418944941930865807714903947479 : Int) = (2068382419534482650367590464103246552794973019235930968897924499646563445 : Int) * 4058476190391322937909961 * 422761544024647154310829584364052688594126204219039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH3) = N3.frac (2068382419534482650367590464103246552794973019235930968897924499646563445) (1715767660637103538364833969464922121608412948418944941930865807714903947479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1715767660637103538364833969464922121608412948418944941930865807714903947479 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8578838303185517691824169847324610608042064742094724709654329038574519737395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1715767660637103538364833969464922121608412948418944941930865807714903947479 + (2068382419534482650367590464103246552794973019235930968897924499646563445 : Int) * 5) * (8578838303185517691824169847324610608042064742094724709654329038574519737395 : Int) = (1726109572734775951616671921785438354372387813515124596775355430213136764704 : Int) * 5 * 1715767660637103538364833969464922121608412948418944941930865807714903947479 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH3)) = N3.frac (1726109572734775951616671921785438354372387813515124596775355430213136764704) (8578838303185517691824169847324610608042064742094724709654329038574519737395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8578838303185517691824169847324610608042064742094724709654329038574519737395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8578838303185517691824169847324610608042064742094724709654329038574519737395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1726109572734775951616671921785438354372387813515124596775355430213136764704 : Int) * 8578838303185517691824169847324610608042064742094724709654329038574519737395 = (1726109572734775951616671921785438354372387813515124596775355430213136764704 : Int) * 8578838303185517691824169847324610608042064742094724709654329038574519737395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH3)) = q11EdgeS005G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 2 3 q11EdgeS005G030082P01LogH3 q11EdgeS005G030082P01LogH2 q11EdgeS005G030082P01LogH3_exact hBridge32
theorem q11EdgeS005G030082P01LogH1_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 1 5 = q11EdgeS005G030082P01LogH1 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH1 = N3.frac (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721) (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595) := by simp only [q11EdgeS005G030082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH2 = N3.frac (1726109572734775951616671921785438354372387813515124596775355430213136764704) (8578838303185517691824169847324610608042064742094724709654329038574519737395) := by simp only [q11EdgeS005G030082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8578838303185517691824169847324610608042064742094724709654329038574519737395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (1726109572734775951616671921785438354372387813515124596775355430213136764704 : Int) * (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) = (58729975643728893760631865945795596923661143942295178518564697130543970302944735846630985236045856 : Int) * 4058476190391322937909961 * 8578838303185517691824169847324610608042064742094724709654329038574519737395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH2) = N3.frac (58729975643728893760631865945795596923661143942295178518564697130543970302944735846630985236045856) (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 + (58729975643728893760631865945795596923661143942295178518564697130543970302944735846630985236045856 : Int) * 3) * (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) = (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721 : Int) * 3 * 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH2)) = N3.frac (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721) (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721 : Int) * 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 = (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721 : Int) * 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH2)) = q11EdgeS005G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 1 4 q11EdgeS005G030082P01LogH2 q11EdgeS005G030082P01LogH1 q11EdgeS005G030082P01LogH2_exact hBridge32
theorem q11EdgeS005G030082P01LogH0_exact : hsum (q11EdgeS005G030082P01LogY ^ 2) 0 6 = q11EdgeS005G030082P01LogH0 := by
  have hBridge1 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge8 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P01LogH0 = N3.frac (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764) (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795) := by simp only [q11EdgeS005G030082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P01LogH1 = N3.frac (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721) (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595) := by simp only [q11EdgeS005G030082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34024477108182403506889 : Int) * (11664400307208902531677036036651782013714349113339514360739224035080524630490874865287360546527609721 : Int) * (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) = (396875121233305099084640590247648487876464528034973075369782157288775710709182255508969859230013105858535942532773126867969 : Int) * 4058476190391322937909961 * 34817010994695520913749212512117959250372063908191657546661978013849941980563790388322188683874691595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH1) = N3.frac (396875121233305099084640590247648487876464528034973075369782157288775710709182255508969859230013105858535942532773126867969) (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 + (396875121233305099084640590247648487876464528034973075369782157288775710709182255508969859230013105858535942532773126867969 : Int) * 1) * (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) = (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764 : Int) * 1 * 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH1)) = N3.frac (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764) (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764 : Int) * 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 = (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764 : Int) * 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P01LogY ^ 2) * q11EdgeS005G030082P01LogH1)) = q11EdgeS005G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 0 5 q11EdgeS005G030082P01LogH1 q11EdgeS005G030082P01LogH0 q11EdgeS005G030082P01LogH1_exact hBridge32
theorem q11EdgeS005G030082P01LogP0_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P01LogP0 := by
  have hBridge1 : q11EdgeS005G030082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P01LogP1_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P01LogP1 := by
  have hBridge1 : q11EdgeS005G030082P01LogP1 = N3.frac (34024477108182403506889) (4058476190391322937909961) := by simp only [q11EdgeS005G030082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34024477108182403506889 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 1 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP0 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34024477108182403506889 : Int) * 4058476190391322937909961 = (34024477108182403506889 : Int) * 4058476190391322937909961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP0 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 0 q11EdgeS005G030082P01LogP0 q11EdgeS005G030082P01LogP1 q11EdgeS005G030082P01LogP0_exact hBridge19
theorem q11EdgeS005G030082P01LogP2_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P01LogP2 := by
  have hBridge1 : q11EdgeS005G030082P01LogP2 = N3.frac (1157665042485228411553160672633349405470458321) (16471228987973265752369983806391663191978943021521) := by simp only [q11EdgeS005G030082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP1 = N3.frac (34024477108182403506889) (4058476190391322937909961) := by simp only [q11EdgeS005G030082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16471228987973265752369983806391663191978943021521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34024477108182403506889 : Int) * (34024477108182403506889 : Int) * (16471228987973265752369983806391663191978943021521 : Int) = (1157665042485228411553160672633349405470458321 : Int) * 4058476190391322937909961 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP1 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (1157665042485228411553160672633349405470458321) (16471228987973265752369983806391663191978943021521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16471228987973265752369983806391663191978943021521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16471228987973265752369983806391663191978943021521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1157665042485228411553160672633349405470458321 : Int) * 16471228987973265752369983806391663191978943021521 = (1157665042485228411553160672633349405470458321 : Int) * 16471228987973265752369983806391663191978943021521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP1 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 1 q11EdgeS005G030082P01LogP1 q11EdgeS005G030082P01LogP2 q11EdgeS005G030082P01LogP1_exact hBridge19
theorem q11EdgeS005G030082P01LogP3_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P01LogP3 := by
  have hBridge1 : q11EdgeS005G030082P01LogP3 = N3.frac (39388947736981663680593826869306754393735420135184490466640510873369) (66848090674172865131097427381750212530197907081257595140163602897983270681) := by simp only [q11EdgeS005G030082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP2 = N3.frac (1157665042485228411553160672633349405470458321) (16471228987973265752369983806391663191978943021521) := by simp only [q11EdgeS005G030082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (16471228987973265752369983806391663191978943021521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66848090674172865131097427381750212530197907081257595140163602897983270681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1157665042485228411553160672633349405470458321 : Int) * (34024477108182403506889 : Int) * (66848090674172865131097427381750212530197907081257595140163602897983270681 : Int) = (39388947736981663680593826869306754393735420135184490466640510873369 : Int) * 16471228987973265752369983806391663191978943021521 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP2 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (39388947736981663680593826869306754393735420135184490466640510873369) (66848090674172865131097427381750212530197907081257595140163602897983270681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66848090674172865131097427381750212530197907081257595140163602897983270681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66848090674172865131097427381750212530197907081257595140163602897983270681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39388947736981663680593826869306754393735420135184490466640510873369 : Int) * 66848090674172865131097427381750212530197907081257595140163602897983270681 = (39388947736981663680593826869306754393735420135184490466640510873369 : Int) * 66848090674172865131097427381750212530197907081257595140163602897983270681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP2 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 2 q11EdgeS005G030082P01LogP2 q11EdgeS005G030082P01LogP3 q11EdgeS005G030082P01LogP2_exact hBridge19
theorem q11EdgeS005G030082P01LogP4_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P01LogP4 := by
  have hBridge1 : q11EdgeS005G030082P01LogP4 = N3.frac (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041) (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441) := by simp only [q11EdgeS005G030082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP3 = N3.frac (39388947736981663680593826869306754393735420135184490466640510873369) (66848090674172865131097427381750212530197907081257595140163602897983270681) := by simp only [q11EdgeS005G030082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (66848090674172865131097427381750212530197907081257595140163602897983270681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39388947736981663680593826869306754393735420135184490466640510873369 : Int) * (34024477108182403506889 : Int) * (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 : Int) = (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041 : Int) * 66848090674172865131097427381750212530197907081257595140163602897983270681 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP3 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041) (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041 : Int) * 271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 = (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041 : Int) * 271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP3 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 3 q11EdgeS005G030082P01LogP3 q11EdgeS005G030082P01LogP4 q11EdgeS005G030082P01LogP3_exact hBridge19
theorem q11EdgeS005G030082P01LogP5_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P01LogP5 := by
  have hBridge1 : q11EdgeS005G030082P01LogP5 = N3.frac (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449) (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801) := by simp only [q11EdgeS005G030082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP4 = N3.frac (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041) (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441) := by simp only [q11EdgeS005G030082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1340188350592325703116012682012072849894395688876058910963925733394486444586629041798139041 : Int) * (34024477108182403506889 : Int) * (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 : Int) = (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449 : Int) * 271301384374250812314928928665854227924977121362532396467495932575454093355042522506406665069153441 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP4 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449) (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449 : Int) * 1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 = (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449 : Int) * 1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP4 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 4 q11EdgeS005G030082P01LogP4 q11EdgeS005G030082P01LogP5 q11EdgeS005G030082P01LogP4_exact hBridge19
theorem q11EdgeS005G030082P01LogP6_exact : (q11EdgeS005G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P01LogP6 := by
  have hBridge1 : q11EdgeS005G030082P01LogP6 = N3.frac (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161) (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761) := by simp only [q11EdgeS005G030082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P01LogP5 = N3.frac (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449) (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801) := by simp only [q11EdgeS005G030082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge10 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge9.trans hBridge8
  have hInt11 : (1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45599207855381319181190602595976309448869786830114238932309897441925993432395775941098531264688487751512423353449 : Int) * (34024477108182403506889 : Int) * (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 : Int) = (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161 : Int) * 1101070208903101425660669252608869250781043364287756931053204076754806091712417030252450778551007450068758537988768151325801 * 4058476190391322937909961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P01LogP5 * (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161) (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161 : Int) * 4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 = (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161 : Int) * 4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P01LogP5 * (q11EdgeS005G030082P01LogY ^ 2)) = q11EdgeS005G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01LogY ^ 2) 5 q11EdgeS005G030082P01LogP5 q11EdgeS005G030082P01LogP6 q11EdgeS005G030082P01LogP5_exact hBridge19
def q11EdgeS005G030082P01LogPositive : QI := ⟨((-482017691593 : Rat) / 549755813888), ((-60252211449 : Rat) / 68719476736)⟩
theorem q11EdgeS005G030082P01LogPositive_exact : logPos q11EdgeS005G030082P01LogArgument q11EdgeS005G030082P01LogK = q11EdgeS005G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P01LogArgument q11EdgeS005G030082P01LogK q11EdgeS005G030082P01LogDown q11EdgeS005G030082P01LogUp q11EdgeS005G030082P01LogY q11EdgeS005G030082P01LogH0 q11EdgeS005G030082P01LogP6 q11EdgeS005G030082P01LogPositive
    q11EdgeS005G030082P01LogDown_exact q11EdgeS005G030082P01LogUp_exact q11EdgeS005G030082P01LogY_exact q11EdgeS005G030082P01LogH0_exact q11EdgeS005G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01LogDown = N3.frac (915054377693) (1099511627776) := by simp only [q11EdgeS005G030082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P01LogUp = N3.frac (457527188847) (549755813888) := by simp only [q11EdgeS005G030082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P01LogY = N3.frac (-184457250083) (2014566005469) := by simp only [q11EdgeS005G030082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P01LogH0 = N3.frac (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764) (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795) := by simp only [q11EdgeS005G030082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P01LogP6 = N3.frac (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161) (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761) := by simp only [q11EdgeS005G030082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (915054377693 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2014566005469 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-184457250083 : Int) * 1 < (0 : Int) * 2014566005469 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P01LogY) = N3.frac (184457250083) (2014566005469) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-184457250083) (2014566005469))
  have hInt18 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-184457250083 : Int) * (141700885263797988058870528008385869004777029611630445893864305340822224147136034471240153106609302531349214984424685880345764 : Int) * (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) = (-26137755630086874909767328711361088160177434872726413523621328645519117548352552898682453592737041477199287095787755233309657604657698412 : Int) * 2014566005469 * 141304010142564682959785887418138220516900565083595472818494523183533448436426852215731183247379289425490679041891912753477795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0) = N3.frac (-26137755630086874909767328711361088160177434872726413523621328645519117548352552898682453592737041477199287095787755233309657604657698412) (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-26137755630086874909767328711361088160177434872726413523621328645519117548352552898682453592737041477199287095787755233309657604657698412 : Int) * (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) = (-52275511260173749819534657422722176320354869745452827047242657291038235096705105797364907185474082954398574191575510466619315209315396824 : Int) * 1 * 284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) = N3.frac (-52275511260173749819534657422722176320354869745452827047242657291038235096705105797364907185474082954398574191575510466619315209315396824) (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9002425084829328407652911946845818761809457184735740922917866199846563632798430954410319092424308744648378782198211276512085210219761352192307744462281306368909 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184457250083 : Int) * (1551489203826672924515442951580509521673231384518299523532551171128385303353439655524278305060462406658239229225052081778811919153410161 : Int) * (9002425084829328407652911946845818761809457184735740922917866199846563632798430954410319092424308744648378782198211276512085210219761352192307744462281306368909 : Int) = (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 2014566005469 * 4468667226782437182191977327840286570830109278557204518734315324932810898595969628192355671564156039992737591857466762887688705153860346946114203761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) = N3.frac (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363) (9002425084829328407652911946845818761809457184735740922917866199846563632798430954410319092424308744648378782198211276512085210219761352192307744462281306368909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2014566005469 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-184457250083 : Int) * (-184457250083 : Int) * (4058476190391322937909961 : Int) = (34024477108182403506889 : Int) * 2014566005469 * 2014566005469 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) = N3.frac (34024477108182403506889) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P01LogY ^ 2) = (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogY) := pow_two q11EdgeS005G030082P01LogY
  have hBridge39 : (q11EdgeS005G030082P01LogY ^ 2) = N3.frac (34024477108182403506889) (4058476190391322937909961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4058476190391322937909961 - (34024477108182403506889 : Int) * 1) * (4058476190391322937909961 : Int) = (4024451713283140534403072 : Int) * 1 * 4058476190391322937909961 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2)) = N3.frac (4024451713283140534403072) (4058476190391322937909961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9002425084829328407652911946845818761809457184735740922917866199846563632798430954410319092424308744648378782198211276512085210219761352192307744462281306368909 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4058476190391322937909961 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8926952717406774070122508701330681677260366509210865967222769256839901969011356756319916756716358824484110145648370497876632138602730533953928224930371540615168 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4024451713283140534403072 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 4058476190391322937909961 * (8926952717406774070122508701330681677260366509210865967222769256839901969011356756319916756716358824484110145648370497876632138602730533953928224930371540615168 : Int) = (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 9002425084829328407652911946845818761809457184735740922917866199846563632798430954410319092424308744648378782198211276512085210219761352192307744462281306368909 * (4024451713283140534403072 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))) = N3.frac (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363) (8926952717406774070122508701330681677260366509210865967222769256839901969011356756319916756716358824484110145648370497876632138602730533953928224930371540615168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8926952717406774070122508701330681677260366509210865967222769256839901969011356756319916756716358824484110145648370497876632138602730533953928224930371540615168 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * (4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 : Int) = (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 1 * 8926952717406774070122508701330681677260366509210865967222769256839901969011356756319916756716358824484110145648370497876632138602730533953928224930371540615168 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2)))) = N3.frac (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363) (4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G030082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G030082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G030082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G030082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((457527188847 : Int) * 1099511627776 - (915054377693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (915054377693 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (915054377693 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (915054377693 : Int) = (1 : Int) * 1099511627776 * (915054377693 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) / q11EdgeS005G030082P01LogDown) = N3.frac (1) (915054377693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-52275511260173749819534657422722176320354869745452827047242657291038235096705105797364907185474082954398574191575510466619315209315396824 : Int) * 4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 - (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855) * (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) = (-315570406280747709121236106888398869921678783929392533721780533741629109110933074904467379788612803923047651520217182032368052805349201835153767220775951829909747 : Int) * 284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 * 4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) = N3.frac (-315570406280747709121236106888398869921678783929392533721780533741629109110933074904467379788612803923047651520217182032368052805349201835153767220775951829909747) (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-315570406280747709121236106888398869921678783929392533721780533741629109110933074904467379788612803923047651520217182032368052805349201835153767220775951829909747 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) * (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Int) = (-143690217675234688175683198875988126373519025348534078971238195098055657230313206456105954981056426224141177439371623728607162098483526515947487321367333036844273754265552326787 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogK : Rat) * L2.hi)) = N3.frac (-143690217675234688175683198875988126373519025348534078971238195098055657230313206456105954981056426224141177439371623728607162098483526515947487321367333036844273754265552326787) (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-52275511260173749819534657422722176320354869745452827047242657291038235096705105797364907185474082954398574191575510466619315209315396824 : Int) * 4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 + (286183432071331168223190042115205704947841950100816309702143534963823097200647237077291175794629078580578877817606594137374077661901755709850293363 : Int) * 284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855) * (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) = (-315570406280527347878541181888867013589250075536582695420202905183158458589010931119622881416063289717685787129710136296448495727863423795354102868879367104020237 : Int) * 284666255269657594561250267179478060643648231805127787736246878436104792373523127459655161677773746760670389182716546788229618410740060855 * 4463476358703387035061254350665340838630183254605432983611384628419950984505678378159958378358179412242055072824185248938316069301365266976964112465185770307584 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) = N3.frac (-315570406280527347878541181888867013589250075536582695420202905183158458589010931119622881416063289717685787129710136296448495727863423795354102868879367104020237) (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (915054377693 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-315570406280527347878541181888867013589250075536582695420202905183158458589010931119622881416063289717685787129710136296448495727863423795354102868879367104020237 : Int) * 915054377693 + (1 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) * (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) = (-315570406278649384732314544531157808034448738551780431562439703810853034896213248878793719869200403094181970324706157656204743171995007720377814014050401014169357 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 * 915054377693 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) / q11EdgeS005G030082P01LogDown)) = N3.frac (-315570406278649384732314544531157808034448738551780431562439703810853034896213248878793719869200403094181970324706157656204743171995007720377814014050401014169357) (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-315570406278649384732314544531157808034448738551780431562439703810853034896213248878793719869200403094181970324706157656204743171995007720377814014050401014169357 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840) * (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Int) = (-143690217675034576367798982495359362612405989354708332589267460455664531941024665701061462159511103137931187398480079057560285111370383984016830421590247118081444814513059753853 : Int) * 1718438398100804008498582925006156222872620553023091698690383081941681129034686175591583975667899073713191203037311320841251686681025627786131183299096521568419840 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) / q11EdgeS005G030082P01LogDown)) + ((q11EdgeS005G030082P01LogK : Rat) * L2.lo)) = N3.frac (-143690217675034576367798982495359362612405989354708332589267460455664531941024665701061462159511103137931187398480079057560285111370383984016830421590247118081444814513059753853) (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-964035383186 : Int) * 163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 ≤ (-143690217675234688175683198875988126373519025348534078971238195098055657230313206456105954981056426224141177439371623728607162098483526515947487321367333036844273754265552326787 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-143690217675234688175683198875988126373519025348534078971238195098055657230313206456105954981056426224141177439371623728607162098483526515947487321367333036844273754265552326787 : Int) * 1099511627776 < ((-964035383186 : Int)+1) * 163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogK : Rat) * L2.hi))) = N3.frac (-964035383186) 1099511627776 := root129_rdn_cert (-964035383186 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-964035383184 : Int)-1) * 163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 < (-143690217675034576367798982495359362612405989354708332589267460455664531941024665701061462159511103137931187398480079057560285111370383984016830421590247118081444814513059753853 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-143690217675034576367798982495359362612405989354708332589267460455664531941024665701061462159511103137931187398480079057560285111370383984016830421590247118081444814513059753853 : Int) * 1099511627776 ≤ (-964035383184 : Int) * 163883056459503556108339588642707464492094092657384080761946018404167282966107003745230100218572528239554519942980892261624497097113192347157591180715229184000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) / q11EdgeS005G030082P01LogDown)) + ((q11EdgeS005G030082P01LogK : Rat) * L2.lo))) = N3.frac (-964035383184) 1099511627776 := root129_rup_cert (-964035383184 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P01LogPositive.lo = N3.frac (-482017691593) (549755813888) := by simp only [q11EdgeS005G030082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P01LogPositive.hi = N3.frac (-60252211449) (68719476736) := by simp only [q11EdgeS005G030082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-964035383186 : Int) * 549755813888 = (-482017691593 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogK : Rat) * L2.hi))) = q11EdgeS005G030082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-964035383184 : Int) * 68719476736 = (-60252211449 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P01LogY * q11EdgeS005G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P01LogY) * q11EdgeS005G030082P01LogP6) / ((1 : Rat) - (q11EdgeS005G030082P01LogY ^ 2))))) + ((q11EdgeS005G030082P01LogUp - q11EdgeS005G030082P01LogDown) / q11EdgeS005G030082P01LogDown)) + ((q11EdgeS005G030082P01LogK : Rat) * L2.lo))) = q11EdgeS005G030082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P01LogValue : QI := ⟨((-482017691593 : Rat) / 549755813888), ((-60252211449 : Rat) / 68719476736)⟩
theorem q11EdgeS005G030082P01LogValue_exact : logI q11EdgeS005G030082P01LogArgument = q11EdgeS005G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P01LogArgument q11EdgeS005G030082P01LogK q11EdgeS005G030082P01LogPositive q11EdgeS005G030082P01LogValue q11EdgeS005G030082P01LogK_exact q11EdgeS005G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01LogArgument = N3.frac (57028541182178700936581347717321918727602849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 137048782396810947967854806326715847006250000 < (57028541182178700936581347717321918727602849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P01LogPositive.lo = N3.frac (-482017691593) (549755813888) := by simp only [q11EdgeS005G030082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P01LogPositive.hi = N3.frac (-60252211449) (68719476736) := by simp only [q11EdgeS005G030082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P01LogValue.lo = N3.frac (-482017691593) (549755813888) := by simp only [q11EdgeS005G030082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P01LogValue.hi = N3.frac (-60252211449) (68719476736) := by simp only [q11EdgeS005G030082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-482017691593 : Int) * 549755813888 = (-482017691593 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P01LogPositive.lo = q11EdgeS005G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-60252211449 : Int) * 68719476736 = (-60252211449 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P01LogPositive.hi = q11EdgeS005G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P01AtanMagnitude : Rat := ((4550527749851024821457 : Rat) / 6026710411162500000000)
def q11EdgeS005G030082P01AtanReduced : Rat := ((4550527749851024821457 : Rat) / 6026710411162500000000)
def q11EdgeS005G030082P01AtanRatio : Rat := ((121979765916599285828 : Rat) / 37758424894203074464371)
def q11EdgeS005G030082P01AtanDown : Rat := ((888001627 : Rat) / 274877906944)
def q11EdgeS005G030082P01AtanUp : Rat := ((3552006509 : Rat) / 1099511627776)
def q11EdgeS005G030082P01AtanIndex : Nat := 3
theorem q11EdgeS005G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P01AtanArgument = q11EdgeS005G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P01AtanArgument = N3.frac (-4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4550527749851024821457 : Int) * 1 < (0 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P01AtanArgument) = N3.frac (4550527749851024821457) (6026710411162500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4550527749851024821457) (6026710411162500000000))
  have hBridge8 : q11EdgeS005G030082P01AtanMagnitude = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4550527749851024821457 : Int) * 6026710411162500000000 = (4550527749851024821457 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P01AtanArgument) = q11EdgeS005G030082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P01AtanMagnitude = q11EdgeS005G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P01AtanMagnitude = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4550527749851024821457 : Int) * 1 ≤ (1 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082P01AtanReduced = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4550527749851024821457 : Int) * 6026710411162500000000 = (4550527749851024821457 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P01AtanMagnitude = q11EdgeS005G030082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082P01AtanIndex_exact : atIdx q11EdgeS005G030082P01AtanReduced = q11EdgeS005G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P01AtanReduced = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6026710411162500000000 ≤ (4550527749851024821457 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6026710411162500000000 ≤ (4550527749851024821457 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 6026710411162500000000 ≤ (4550527749851024821457 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G030082P01AtanIndex]
theorem q11EdgeS005G030082P01AtanRatio_exact : (q11EdgeS005G030082P01AtanReduced - (q11EdgeS005G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P01AtanReduced * ((q11EdgeS005G030082P01AtanIndex : Rat) / 4)) = q11EdgeS005G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P01AtanReduced = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G030082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4550527749851024821457 : Int) * 4 - (3 : Int) * 6026710411162500000000) * (6026710411162500000000 : Int) = (30494941479149821457 : Int) * 6026710411162500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P01AtanReduced - ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (30494941479149821457) (6026710411162500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4550527749851024821457 : Int) * (3 : Int) * (8035613881550000000000 : Int) = (4550527749851024821457 : Int) * 6026710411162500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P01AtanReduced * ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4550527749851024821457) (8035613881550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8035613881550000000000 + (4550527749851024821457 : Int) * 1) * (8035613881550000000000 : Int) = (12586141631401024821457 : Int) * 1 * 8035613881550000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P01AtanReduced * ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12586141631401024821457) (8035613881550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37758424894203074464371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12586141631401024821457 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (30494941479149821457 : Int) * 8035613881550000000000 * (37758424894203074464371 : Int) = (121979765916599285828 : Int) * 6026710411162500000000 * (12586141631401024821457 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P01AtanReduced - ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P01AtanReduced * ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (121979765916599285828) (37758424894203074464371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P01AtanRatio = N3.frac (121979765916599285828) (37758424894203074464371) := by simp only [q11EdgeS005G030082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (37758424894203074464371 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (37758424894203074464371 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (121979765916599285828 : Int) * 37758424894203074464371 = (121979765916599285828 : Int) * 37758424894203074464371 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P01AtanReduced - ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P01AtanReduced * ((q11EdgeS005G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P01AtanDown_exact : rdn q11EdgeS005G030082P01AtanRatio = q11EdgeS005G030082P01AtanDown := by
  have hBridge1 : q11EdgeS005G030082P01AtanRatio = N3.frac (121979765916599285828) (37758424894203074464371) := by simp only [q11EdgeS005G030082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37758424894203074464371 : Nat) := by decide +kernel
  have hInt3 : (3552006508 : Int) * 37758424894203074464371 ≤ (121979765916599285828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (121979765916599285828 : Int) * 1099511627776 < ((3552006508 : Int)+1) * 37758424894203074464371 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P01AtanRatio) = N3.frac (3552006508) 1099511627776 := root129_rdn_cert (3552006508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3552006508 : Int) * 274877906944 = (888001627 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P01AtanRatio) = q11EdgeS005G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P01AtanUp_exact : rup q11EdgeS005G030082P01AtanRatio = q11EdgeS005G030082P01AtanUp := by
  have hBridge1 : q11EdgeS005G030082P01AtanRatio = N3.frac (121979765916599285828) (37758424894203074464371) := by simp only [q11EdgeS005G030082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37758424894203074464371 : Nat) := by decide +kernel
  have hInt3 : ((3552006509 : Int)-1) * 37758424894203074464371 < (121979765916599285828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (121979765916599285828 : Int) * 1099511627776 ≤ (3552006509 : Int) * 37758424894203074464371 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P01AtanRatio) = N3.frac (3552006509) 1099511627776 := root129_rup_cert (3552006509 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P01AtanUp = N3.frac (3552006509) (1099511627776) := by simp only [q11EdgeS005G030082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3552006509 : Int) * 1099511627776 = (3552006509 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P01AtanRatio) = q11EdgeS005G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P01AtanH0 : Rat := ((8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G030082P01AtanH1 : Rat := ((37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G030082P01AtanH2 : Rat := ((298929660269031503016117085900313967566459359379025640484943469535540653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G030082P01AtanH3 : Rat := ((565185498620015373611412374781477744885221387599 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G030082P01AtanH4 : Rat := ((831129404063051565786335 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P01AtanP1 : Rat := ((788546889554647129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G030082P01AtanP2 : Rat := ((621806197026308857439096799707942641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G030082P01AtanP3 : Rat := ((490323342570899922661794833625419610462092273327327689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G030082P01AtanP4 : Rat := ((386642946660320830183932036262283767606846362926299770578595100946054881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G030082P01AtanP5 : Rat := ((304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G030082P01AtanP6 : Rat := ((240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G030082P01AtanH6_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 6 0 = q11EdgeS005G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P01AtanH5_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 5 1 = q11EdgeS005G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-788546889554647129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH6)) = q11EdgeS005G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 5 0 q11EdgeS005G030082P01AtanH6 q11EdgeS005G030082P01AtanH5 q11EdgeS005G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48d0f5546532bed6 : q11EdgeS005G030082P01AtanH4 = N3.frac (831129404063051565786335) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanH4_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 4 2 = q11EdgeS005G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH4 = N3.frac (831129404063051565786335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48d0f5546532bed6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-788546889554647129 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-788546889554647129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH5) = N3.frac (-788546889554647129) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-788546889554647129 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831129404063051565786335 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH5)) = N3.frac (831129404063051565786335) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831129404063051565786335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831129404063051565786335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH5)) = q11EdgeS005G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 4 1 q11EdgeS005G030082P01AtanH5 q11EdgeS005G030082P01AtanH4 q11EdgeS005G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7d9b0c9869fbe6f : q11EdgeS005G030082P01AtanH3 = N3.frac (565185498620015373611412374781477744885221387599) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanH3_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 3 3 = q11EdgeS005G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH3 = N3.frac (565185498620015373611412374781477744885221387599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e7d9b0c9869fbe6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH4 = N3.frac (831129404063051565786335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48d0f5546532bed6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-788546889554647129 : Int) * (831129404063051565786335 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-655384506391326809838445788904160335182215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH4) = N3.frac (-655384506391326809838445788904160335182215) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-655384506391326809838445788904160335182215 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565185498620015373611412374781477744885221387599 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH4)) = N3.frac (565185498620015373611412374781477744885221387599) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565185498620015373611412374781477744885221387599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565185498620015373611412374781477744885221387599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH4)) = q11EdgeS005G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 3 2 q11EdgeS005G030082P01AtanH4 q11EdgeS005G030082P01AtanH3 q11EdgeS005G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_623e6b697bab1583 : q11EdgeS005G030082P01AtanH2 = N3.frac (298929660269031503016117085900313967566459359379025640484943469535540653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanH2_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 2 4 = q11EdgeS005G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH2 = N3.frac (298929660269031503016117085900313967566459359379025640484943469535540653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_623e6b697bab1583
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH3 = N3.frac (565185498620015373611412374781477744885221387599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e7d9b0c9869fbe6f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-788546889554647129 : Int) * (565185498620015373611412374781477744885221387599 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-445675266958205430155476911939468565859595620845437106672181553271 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH3) = N3.frac (-445675266958205430155476911939468565859595620845437106672181553271) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-445675266958205430155476911939468565859595620845437106672181553271 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298929660269031503016117085900313967566459359379025640484943469535540653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH3)) = N3.frac (298929660269031503016117085900313967566459359379025640484943469535540653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298929660269031503016117085900313967566459359379025640484943469535540653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298929660269031503016117085900313967566459359379025640484943469535540653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH3)) = q11EdgeS005G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 2 3 q11EdgeS005G030082P01AtanH3 q11EdgeS005G030082P01AtanH2 q11EdgeS005G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a6ede31a289daa8 : q11EdgeS005G030082P01AtanH1 = N3.frac (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanH1_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 1 5 = q11EdgeS005G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH1 = N3.frac (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6a6ede31a289daa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH2 = N3.frac (298929660269031503016117085900313967566459359379025640484943469535540653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_623e6b697bab1583
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-788546889554647129 : Int) * (298929660269031503016117085900313967566459359379025640484943469535540653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-235720053800772172587516935704882525670233950892599441030390418555476919961365103649235237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH2) = N3.frac (-235720053800772172587516935704882525670233950892599441030390418555476919961365103649235237) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-235720053800772172587516935704882525670233950892599441030390418555476919961365103649235237 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH2)) = N3.frac (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH2)) = q11EdgeS005G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 1 4 q11EdgeS005G030082P01AtanH2 q11EdgeS005G030082P01AtanH1 q11EdgeS005G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82399d1609c602bf : q11EdgeS005G030082P01AtanH0 = N3.frac (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanH0_exact : hsum (-q11EdgeS005G030082P01AtanDown ^ 2) 0 6 = q11EdgeS005G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge8 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (-788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P01AtanH0 = N3.frac (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_82399d1609c602bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P01AtanH1 = N3.frac (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6a6ede31a289daa8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-788546889554647129 : Int) * (37644189122607502102068288804869603533705465680995609312314845113650410942706500965165534273243 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-29684208242439026771034189637407095264730618424383345417457545069566976168808647715199123671153436185432331469347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH1) = N3.frac (-29684208242439026771034189637407095264730618424383345417457545069566976168808647715199123671153436185432331469347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-29684208242439026771034189637407095264730618424383345417457545069566976168808647715199123671153436185432331469347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH1)) = N3.frac (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P01AtanDown ^ 2)) * q11EdgeS005G030082P01AtanH1)) = q11EdgeS005G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P01AtanDown ^ 2) 0 5 q11EdgeS005G030082P01AtanH1 q11EdgeS005G030082P01AtanH0 q11EdgeS005G030082P01AtanH1_exact hBridge33
theorem q11EdgeS005G030082P01AtanP0_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2e27a4de8aa238e : q11EdgeS005G030082P01AtanP1 = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP1_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP1 = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2e27a4de8aa238e
  have hBridge2 : q11EdgeS005G030082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP0 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788546889554647129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (788546889554647129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP0 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 0 q11EdgeS005G030082P01AtanP0 q11EdgeS005G030082P01AtanP1 q11EdgeS005G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d730972dc1c9239c : q11EdgeS005G030082P01AtanP2 = N3.frac (621806197026308857439096799707942641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP2_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP2 = N3.frac (621806197026308857439096799707942641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d730972dc1c9239c
  have hBridge2 : q11EdgeS005G030082P01AtanP1 = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2e27a4de8aa238e
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788546889554647129 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (621806197026308857439096799707942641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP1 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (621806197026308857439096799707942641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (621806197026308857439096799707942641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (621806197026308857439096799707942641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP1 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 1 q11EdgeS005G030082P01AtanP1 q11EdgeS005G030082P01AtanP2 q11EdgeS005G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f7f6eabce1d594a : q11EdgeS005G030082P01AtanP3 = N3.frac (490323342570899922661794833625419610462092273327327689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP3_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP3 = N3.frac (490323342570899922661794833625419610462092273327327689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f7f6eabce1d594a
  have hBridge2 : q11EdgeS005G030082P01AtanP2 = N3.frac (621806197026308857439096799707942641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d730972dc1c9239c
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (621806197026308857439096799707942641 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (490323342570899922661794833625419610462092273327327689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP2 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (490323342570899922661794833625419610462092273327327689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490323342570899922661794833625419610462092273327327689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (490323342570899922661794833625419610462092273327327689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP2 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 2 q11EdgeS005G030082P01AtanP2 q11EdgeS005G030082P01AtanP3 q11EdgeS005G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6dc08a3ad7bb7b21 : q11EdgeS005G030082P01AtanP4 = N3.frac (386642946660320830183932036262283767606846362926299770578595100946054881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP4_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP4 = N3.frac (386642946660320830183932036262283767606846362926299770578595100946054881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6dc08a3ad7bb7b21
  have hBridge2 : q11EdgeS005G030082P01AtanP3 = N3.frac (490323342570899922661794833625419610462092273327327689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f7f6eabce1d594a
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490323342570899922661794833625419610462092273327327689 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (386642946660320830183932036262283767606846362926299770578595100946054881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP3 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (386642946660320830183932036262283767606846362926299770578595100946054881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386642946660320830183932036262283767606846362926299770578595100946054881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (386642946660320830183932036262283767606846362926299770578595100946054881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP3 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 3 q11EdgeS005G030082P01AtanP3 q11EdgeS005G030082P01AtanP4 q11EdgeS005G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_78061db4b6dbbd9c : q11EdgeS005G030082P01AtanP5 = N3.frac (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP5_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP5 = N3.frac (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_78061db4b6dbbd9c
  have hBridge2 : q11EdgeS005G030082P01AtanP4 = N3.frac (386642946660320830183932036262283767606846362926299770578595100946054881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6dc08a3ad7bb7b21
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386642946660320830183932036262283767606846362926299770578595100946054881 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP4 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP4 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 4 q11EdgeS005G030082P01AtanP4 q11EdgeS005G030082P01AtanP5 q11EdgeS005G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9ba2f563214b8bd : q11EdgeS005G030082P01AtanP6 = N3.frac (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanP6_exact : (q11EdgeS005G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P01AtanP6 = N3.frac (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d9ba2f563214b8bd
  have hBridge2 : q11EdgeS005G030082P01AtanP5 = N3.frac (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_78061db4b6dbbd9c
  have hBridge3 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (888001627 : Int) * (888001627 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788546889554647129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P01AtanDown ^ 2) = (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanDown) := pow_two q11EdgeS005G030082P01AtanDown
  have hBridge10 : (q11EdgeS005G030082P01AtanDown ^ 2) = N3.frac (788546889554647129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304886092957239330696683991662473498825577257272939156312329103186428974829009732623086649 : Int) * (788546889554647129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P01AtanP5 * (q11EdgeS005G030082P01AtanDown ^ 2)) = N3.frac (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P01AtanP5 * (q11EdgeS005G030082P01AtanDown ^ 2)) = q11EdgeS005G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P01AtanDown ^ 2) 5 q11EdgeS005G030082P01AtanP5 q11EdgeS005G030082P01AtanP6 q11EdgeS005G030082P01AtanP5_exact hBridge19
def q11EdgeS005G030082P01AtanSeries : QI := ⟨((7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093 : Rat) / (45045 * 2 ^ 494)), ((7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G030082P01AtanShifted : QI := ⟨((142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G030082P01AtanPositive : QI := ⟨((142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G030082P01AtanValue : QI := ⟨((-355544472879 : Rat) / 549755813888), ((-177772236439 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c374b20666489d0f : q11EdgeS005G030082P01AtanSeries.lo = N3.frac (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6607dc51b63799f8 : q11EdgeS005G030082P01AtanSeries.hi = N3.frac (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanSeries_exact : atser q11EdgeS005G030082P01AtanRatio = q11EdgeS005G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P01AtanRatio q11EdgeS005G030082P01AtanDown q11EdgeS005G030082P01AtanUp q11EdgeS005G030082P01AtanH0 q11EdgeS005G030082P01AtanP6 q11EdgeS005G030082P01AtanSeries
    q11EdgeS005G030082P01AtanDown_exact q11EdgeS005G030082P01AtanUp_exact q11EdgeS005G030082P01AtanH0_exact q11EdgeS005G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01AtanDown = N3.frac (888001627) (274877906944) := by simp only [q11EdgeS005G030082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P01AtanUp = N3.frac (3552006509) (1099511627776) := by simp only [q11EdgeS005G030082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P01AtanH0 = N3.frac (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_82399d1609c602bf
  have hBridge7 : q11EdgeS005G030082P01AtanP6 = N3.frac (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d9ba2f563214b8bd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (888001627 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (888001627 : Int) * (8532967282698436965382408587497713957567316305141748910682134832811894554163695864386686836699843390025999941819350493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (7577288830173980975616521502876741853100385840989501498311213411370335349049801551908549268128944240988283520637488577867252111 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) = N3.frac (7577288830173980975616521502876741853100385840989501498311213411370335349049801551908549268128944240988283520637488577867252111) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (888001627 : Int) * (240416980269900080380072278778342761339704963013920093110501899102134119506372514261980300758837609986080721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) = N3.frac (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat)) = N3.frac (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((7577288830173980975616521502876741853100385840989501498311213411370335349049801551908549268128944240988283520637488577867252111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) - ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat))) = N3.frac (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((7577288830173980975616521502876741853100385840989501498311213411370335349049801551908549268128944240988283520637488577867252111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (213490669638098170504934961932765944433330706856335866330117177189284937293871229532719211315797132296431127601333067 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (7442808838948319397955697881556163573300668660024334059906029511238128966932185330144089487775402132052962143784910452948767175198087106655246258426403 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) + ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat))) = N3.frac (7442808838948319397955697881556163573300668660024334059906029511238128966932185330144089487775402132052962143784910452948767175198087106655246258426403) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3552006509 : Int) * 274877906944 - (888001627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P01AtanUp - q11EdgeS005G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7442808838948319397955697881556163573300668660024334059906029511238128966932185330144089487775402132052962143784910452948767175198087106655246258426403 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) + ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P01AtanUp - q11EdgeS005G030082P01AtanDown)) = N3.frac (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P01AtanSeries.lo = N3.frac (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c374b20666489d0f
  have hBridge52 : q11EdgeS005G030082P01AtanSeries.hi = N3.frac (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6607dc51b63799f8
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) - ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat))) = q11EdgeS005G030082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanH0) + ((q11EdgeS005G030082P01AtanDown * q11EdgeS005G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P01AtanUp - q11EdgeS005G030082P01AtanDown)) = q11EdgeS005G030082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75c4ab2e864cd681 : q11EdgeS005G030082P01AtanShifted.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b62bf3ff9b0e2d47 : q11EdgeS005G030082P01AtanShifted.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanShifted_exact : atanS q11EdgeS005G030082P01AtanReduced = q11EdgeS005G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P01AtanReduced q11EdgeS005G030082P01AtanRatio q11EdgeS005G030082P01AtanIndex q11EdgeS005G030082P01AtanSeries q11EdgeS005G030082P01AtanShifted
    q11EdgeS005G030082P01AtanIndex_exact q11EdgeS005G030082P01AtanRatio_exact q11EdgeS005G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P01AtanSeries.lo = N3.frac (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c374b20666489d0f
  have hBridge9 : q11EdgeS005G030082P01AtanSeries.hi = N3.frac (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6607dc51b63799f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (7442808838948319397955697881554684082960076639702734860619835443243205985133670922590421775737480387437515616164248708814348701071272838940969020272093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G030082P01AtanSeries.lo) = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (7442808841043708219453017074182998192584839172021759665804285000862431432346066721060442092974011788334656851668721511237039814239115338998346877915683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G030082P01AtanSeries.hi) = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P01AtanShifted.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75c4ab2e864cd681
  have hBridge21 : q11EdgeS005G030082P01AtanShifted.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b62bf3ff9b0e2d47
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G030082P01AtanSeries.lo) = q11EdgeS005G030082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G030082P01AtanSeries.hi) = q11EdgeS005G030082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_848d006ab42dbc1b : q11EdgeS005G030082P01AtanPositive.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c01eca682658dcb : q11EdgeS005G030082P01AtanPositive.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P01AtanPositive_exact : atanP q11EdgeS005G030082P01AtanMagnitude = q11EdgeS005G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P01AtanMagnitude q11EdgeS005G030082P01AtanReduced q11EdgeS005G030082P01AtanShifted q11EdgeS005G030082P01AtanPositive
    q11EdgeS005G030082P01AtanReduced_exact q11EdgeS005G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01AtanMagnitude = N3.frac (4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4550527749851024821457 : Int) * 1 ≤ (1 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P01AtanShifted.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75c4ab2e864cd681
  have hBridge10 : q11EdgeS005G030082P01AtanShifted.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b62bf3ff9b0e2d47
  have hBridge11 : q11EdgeS005G030082P01AtanPositive.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_848d006ab42dbc1b
  have hBridge12 : q11EdgeS005G030082P01AtanPositive.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c01eca682658dcb
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G030082P01AtanShifted.lo = q11EdgeS005G030082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G030082P01AtanShifted.hi = q11EdgeS005G030082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G030082P01AtanValue_exact : atanI q11EdgeS005G030082P01AtanArgument = q11EdgeS005G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P01AtanArgument q11EdgeS005G030082P01AtanMagnitude q11EdgeS005G030082P01AtanPositive q11EdgeS005G030082P01AtanValue
    q11EdgeS005G030082P01AtanMagnitude_exact q11EdgeS005G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01AtanArgument = N3.frac (-4550527749851024821457) (6026710411162500000000) := by simp only [q11EdgeS005G030082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4550527749851024821457 : Int) * 1 < (0 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P01AtanPositive.lo = N3.frac (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_848d006ab42dbc1b
  have hBridge10 : q11EdgeS005G030082P01AtanPositive.hi = N3.frac (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c01eca682658dcb
  have hBridge11 : (-q11EdgeS005G030082P01AtanPositive.hi) = N3.frac (-142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-711088945758 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131040962585520956131106536564433395956814359255994181395535804190427526608945276871571034117983460299269747207726359242503469399729359758187928974818111421800477884416 rfl
  have hInt14 : (-142098219683683113832863418514583057096830911113287463289373627099454500552034027894677061271843045297368756663261754877893184761188570173268510337878490590127677831859 : Int) * 1099511627776 < ((-711088945758 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88676480303516340841681037210618441922006895957042733433293454006955082727205258063302697776539970702127759217842017833005052576010547759971197553181888578199522115583 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P01AtanPositive.hi)) = N3.frac (-711088945758) 1099511627776 := root129_rdn_cert (-711088945758 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P01AtanPositive.lo) = N3.frac (-142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-711088945756 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131040962827102839412967386910895840204561414979989417855153984126486561043423488647223786674188277218277314069594551855907414822288894146182958528112952909592101126143 rfl
  have hInt19 : (-142098219683483281982449025703134343237584643836341728086132214142960943632244910035703958035939384977649838547793272782720311738141617890776763235423740100639303861581 : Int) * 1099511627776 ≤ (-711088945756 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88676480061934457559820186864155997674259840233047496973675274070896048292727046287649945220335153783120192355973825219601107153451013371976167999887047090407898873856 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P01AtanPositive.lo)) = N3.frac (-711088945756) 1099511627776 := root129_rup_cert (-711088945756 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P01AtanValue.lo = N3.frac (-355544472879) (549755813888) := by simp only [q11EdgeS005G030082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P01AtanValue.hi = N3.frac (-177772236439) (274877906944) := by simp only [q11EdgeS005G030082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-711088945758 : Int) * 549755813888 = (-355544472879 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P01AtanPositive.hi)) = q11EdgeS005G030082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-711088945756 : Int) * 274877906944 = (-177772236439 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P01AtanPositive.lo)) = q11EdgeS005G030082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P01 : EV := ⟨⟨((248681960845 : Rat) / 1099511627776), ((248681960847 : Rat) / 1099511627776)⟩, ⟨((-482017691593 : Rat) / 1099511627776), ((-60252211449 : Rat) / 137438953472)⟩, ⟨((-355544472879 : Rat) / 549755813888), ((-177772236439 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G030082P01AtU_exact : edge q11EdgeS005G030082P01U q11EdgeS005G030082Y = q11EdgeS005G030082P01 := by
  refine q11Edge082_exact q11EdgeS005G030082P01U q11EdgeS005G030082Y q11EdgeS005G030082P01LogArgument q11EdgeS005G030082P01AtanArgument q11EdgeS005G030082P01LogValue q11EdgeS005G030082P01AtanValue q11EdgeS005G030082P01
    q11EdgeS005G030082P01LogArgument_exact q11EdgeS005G030082P01AtanArgument_exact q11EdgeS005G030082P01LogValue_exact q11EdgeS005G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P01U = N3.frac (-4550527749851024821457) (11706783605961585722500) := by simp only [q11EdgeS005G030082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11706783605961585722500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4550527749851024821457 : Int) * 1 < (0 : Int) * 11706783605961585722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P01LogValue.lo = N3.frac (-482017691593) (549755813888) := by simp only [q11EdgeS005G030082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P01LogValue.hi = N3.frac (-60252211449) (68719476736) := by simp only [q11EdgeS005G030082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-482017691593 : Int) * (1099511627776 : Int) = (-482017691593 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) = N3.frac (-482017691593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-60252211449 : Int) * (137438953472 : Int) = (-60252211449 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) = N3.frac (-60252211449) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P01AtanValue.lo = N3.frac (-355544472879) (549755813888) := by simp only [q11EdgeS005G030082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P01AtanValue.hi = N3.frac (-177772236439) (274877906944) := by simp only [q11EdgeS005G030082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-60252211449 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-197691164921 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-197691164921) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1608968087326526761934017003520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4550527749851024821457 : Int) * (-197691164921 : Int) * (1608968087326526761934017003520000 : Int) = (899599131873385981159520366509897 : Int) * 11706783605961585722500 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (899599131873385981159520366509897) (1608968087326526761934017003520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-355544472879 : Int) * (40224202183163169048350425088 : Int) = (-13392272352069702625698984375 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.lo) = N3.frac (-13392272352069702625698984375) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1608968087326526761934017003520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1608968087326526761934017003520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((899599131873385981159520366509897 : Int) * 40224202183163169048350425088 + (-13392272352069702625698984375 : Int) * 1608968087326526761934017003520000) * (1608968087326526761934017003520000 : Int) = (363908237790597876131560991509897 : Int) * 1608968087326526761934017003520000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.lo)) = N3.frac (363908237790597876131560991509897) (1608968087326526761934017003520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-482017691593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1581529319369 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1581529319369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4550527749851024821457 : Int) * (-1581529319369 : Int) * (12871744698612214095472136028160000 : Int) = (7196793054991638377026013956900633 : Int) * 11706783605961585722500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (7196793054991638377026013956900633) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-177772236439 : Int) * (20112101091581584524175212544 : Int) = (-6696136176016017842814609375 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.hi) = N3.frac (-6696136176016017842814609375) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7196793054991638377026013956900633 : Int) * 20112101091581584524175212544 + (-6696136176016017842814609375 : Int) * 12871744698612214095472136028160000) * (12871744698612214095472136028160000 : Int) = (2911265902341386957624663956900633 : Int) * 12871744698612214095472136028160000 * 20112101091581584524175212544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.hi)) = N3.frac (2911265902341386957624663956900633) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1608968087326526761934017003520000 : Nat) := by decide +kernel
  have hInt79 : (248681960845 : Int) * 1608968087326526761934017003520000 ≤ (363908237790597876131560991509897 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (363908237790597876131560991509897 : Int) * 1099511627776 < ((248681960845 : Int)+1) * 1608968087326526761934017003520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.lo))) = N3.frac (248681960845) 1099511627776 := root129_rdn_cert (248681960845 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12871744698612214095472136028160000 : Nat) := by decide +kernel
  have hInt83 : ((248681960847 : Int)-1) * 12871744698612214095472136028160000 < (2911265902341386957624663956900633 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2911265902341386957624663956900633 : Int) * 1099511627776 ≤ (248681960847 : Int) * 12871744698612214095472136028160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.hi))) = N3.frac (248681960847) 1099511627776 := root129_rup_cert (248681960847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P01.g.lo = N3.frac (248681960845) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (248681960845 : Int) * 1099511627776 = (248681960845 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.lo))) = q11EdgeS005G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P01.g.hi = N3.frac (248681960847) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (248681960847 : Int) * 1099511627776 = (248681960847 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P01AtanValue.hi))) = q11EdgeS005G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P01.l.lo = N3.frac (-482017691593) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-482017691593 : Int) * 1099511627776 = (-482017691593 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.lo) = q11EdgeS005G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P01.l.hi = N3.frac (-60252211449) (137438953472) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-60252211449 : Int) * 137438953472 = (-60252211449 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P01LogValue.hi) = q11EdgeS005G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P01.a.lo = N3.frac (-355544472879) (549755813888) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-355544472879 : Int) * 549755813888 = (-355544472879 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P01AtanValue.lo = q11EdgeS005G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P01.a.hi = N3.frac (-177772236439) (274877906944) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-177772236439 : Int) * 274877906944 = (-177772236439 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P01AtanValue.hi = q11EdgeS005G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P01_exact : edge (q11EdgeS005G030082X - pinnedEdge 1) q11EdgeS005G030082Y = q11EdgeS005G030082P01 := by
  rw [q11EdgeS005G030082P01U_exact]
  exact q11EdgeS005G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
