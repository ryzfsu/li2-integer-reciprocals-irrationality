/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G021.Coordinates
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

def q11EdgeS005G021082P03U : Rat := ((-1841046037589256572241 : Rat) / 6497414909170867611250)
def q11EdgeS005G021082P03LogArgument : Rat := ((37786911169001785873743374075763212851762081 : Rat) / 42216400501915873810631127993074281126562500)
def q11EdgeS005G021082P03AtanArgument : Rat := ((-1841046037589256572241 : Rat) / 5864934838212500000000)
theorem q11EdgeS005G021082P03U_exact : q11EdgeS005G021082X - pinnedEdge 3 = q11EdgeS005G021082P03U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (20 : Int) * 25989659636683470445000) * (6497414909170867611250 : Int) = (-1841046037589256572241 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 3) = N3.frac (-1841046037589256572241) (6497414909170867611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P03U = N3.frac (-1841046037589256572241) (6497414909170867611250) := by simp only [q11EdgeS005G021082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1841046037589256572241 : Int) * 6497414909170867611250 = (-1841046037589256572241 : Int) * 6497414909170867611250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 3) = q11EdgeS005G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P03LogArgument_exact : q11EdgeS005G021082P03U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P03LogArgument := by
  have hBridge1 : q11EdgeS005G021082P03U = N3.frac (-1841046037589256572241) (6497414909170867611250) := by simp only [q11EdgeS005G021082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1841046037589256572241 : Int) * (-1841046037589256572241 : Int) * (42216400501915873810631127993074281126562500 : Int) = (3389450512523102323548217825763212851762081 : Int) * 6497414909170867611250 * 6497414909170867611250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03U * q11EdgeS005G021082P03U) = N3.frac (3389450512523102323548217825763212851762081) (42216400501915873810631127993074281126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03U ^ 2) = (q11EdgeS005G021082P03U * q11EdgeS005G021082P03U) := pow_two q11EdgeS005G021082P03U
  have hBridge8 : (q11EdgeS005G021082P03U ^ 2) = N3.frac (3389450512523102323548217825763212851762081) (42216400501915873810631127993074281126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3389450512523102323548217825763212851762081 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 42216400501915873810631127993074281126562500) * (42216400501915873810631127993074281126562500 : Int) = (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P03U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P03LogArgument = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := by simp only [q11EdgeS005G021082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 = (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P03U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P03AtanArgument_exact : q11EdgeS005G021082P03U / q11EdgeS005G021082Y = q11EdgeS005G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P03U = N3.frac (-1841046037589256572241) (6497414909170867611250) := by simp only [q11EdgeS005G021082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1841046037589256572241 : Int) * 5197931927336694089 * (5864934838212500000000 : Int) = (-1841046037589256572241 : Int) * 6497414909170867611250 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03U / q11EdgeS005G021082Y) = N3.frac (-1841046037589256572241) (5864934838212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P03AtanArgument = N3.frac (-1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1841046037589256572241 : Int) * 5864934838212500000000 = (-1841046037589256572241 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P03U / q11EdgeS005G021082Y) = q11EdgeS005G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P03LogK : Int := 0
def q11EdgeS005G021082P03LogDown : Rat := ((492073550967 : Rat) / 549755813888)
def q11EdgeS005G021082P03LogUp : Rat := ((984147101935 : Rat) / 1099511627776)
def q11EdgeS005G021082P03LogY : Rat := ((-57682262921 : Rat) / 1041829364855)
theorem q11EdgeS005G021082P03LogK_exact : logRed q11EdgeS005G021082P03LogArgument = q11EdgeS005G021082P03LogK := by
  have hBridge1 : q11EdgeS005G021082P03LogArgument = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := by simp only [q11EdgeS005G021082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (42216400501915873810631127993074281126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3178530137773848985828575286234437718212679 : Int) * 37786911169001785873743374075763212851762081 + (2845027869171478158285412551254241060456842 : Int) * 42216400501915873810631127993074281126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P03LogArgument.num = (37786911169001785873743374075763212851762081 : Int) ∧ q11EdgeS005G021082P03LogArgument.den = (42216400501915873810631127993074281126562500 : Nat) := N3.canonical hInt2 (-3178530137773848985828575286234437718212679) (2845027869171478158285412551254241060456842) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37786911169001785873743374075763212851762081 := by decide +kernel
  have hInt6 : (37786911169001785873743374075763212851762081 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 37786911169001785873743374075763212851762081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 42216400501915873810631127993074281126562500 := by decide +kernel
  have hInt9 : (42216400501915873810631127993074281126562500 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 42216400501915873810631127993074281126562500 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37786911169001785873743374075763212851762081 : Int) * 1 * (42216400501915873810631127993074281126562500 : Int) = (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P03LogArgument / pow2z (0 : Int)) = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (42216400501915873810631127993074281126562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (37786911169001785873743374075763212851762081 : Int) * 3 ≤ (4 : Int) * 42216400501915873810631127993074281126562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (42216400501915873810631127993074281126562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 42216400501915873810631127993074281126562500 ≤ (37786911169001785873743374075763212851762081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37786911169001785873743374075763212851762081 : Int) - (Nat.log2 42216400501915873810631127993074281126562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082P03LogDown_exact : rdn (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK) = q11EdgeS005G021082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogArgument = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := by simp only [q11EdgeS005G021082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37786911169001785873743374075763212851762081 : Int) * 1 * (42216400501915873810631127993074281126562500 : Int) = (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK) = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42216400501915873810631127993074281126562500 : Nat) := by decide +kernel
  have hInt17 : (984147101934 : Int) * 42216400501915873810631127993074281126562500 ≤ (37786911169001785873743374075763212851762081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37786911169001785873743374075763212851762081 : Int) * 1099511627776 < ((984147101934 : Int)+1) * 42216400501915873810631127993074281126562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK)) = N3.frac (984147101934) 1099511627776 := root129_rdn_cert (984147101934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P03LogDown = N3.frac (492073550967) (549755813888) := by simp only [q11EdgeS005G021082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984147101934 : Int) * 549755813888 = (492073550967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK)) = q11EdgeS005G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P03LogUp_exact : rup (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK) = q11EdgeS005G021082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogArgument = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := by simp only [q11EdgeS005G021082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42216400501915873810631127993074281126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37786911169001785873743374075763212851762081 : Int) * 1 * (42216400501915873810631127993074281126562500 : Int) = (37786911169001785873743374075763212851762081 : Int) * 42216400501915873810631127993074281126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK) = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42216400501915873810631127993074281126562500 : Nat) := by decide +kernel
  have hInt17 : ((984147101935 : Int)-1) * 42216400501915873810631127993074281126562500 < (37786911169001785873743374075763212851762081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37786911169001785873743374075763212851762081 : Int) * 1099511627776 ≤ (984147101935 : Int) * 42216400501915873810631127993074281126562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK)) = N3.frac (984147101935) 1099511627776 := root129_rup_cert (984147101935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P03LogUp = N3.frac (984147101935) (1099511627776) := by simp only [q11EdgeS005G021082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984147101935 : Int) * 1099511627776 = (984147101935 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P03LogArgument / pow2z q11EdgeS005G021082P03LogK)) = q11EdgeS005G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P03LogY_exact : logCoordinate q11EdgeS005G021082P03LogDown = q11EdgeS005G021082P03LogY := by
  have hBridge1 : q11EdgeS005G021082P03LogDown = N3.frac (492073550967) (549755813888) := by simp only [q11EdgeS005G021082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((492073550967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-57682262921 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P03LogDown - (1 : Rat)) = N3.frac (-57682262921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((492073550967 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1041829364855 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P03LogDown + (1 : Rat)) = N3.frac (1041829364855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-57682262921 : Int) * 549755813888 * (1041829364855 : Int) = (-57682262921 : Int) * 549755813888 * (1041829364855 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P03LogDown - (1 : Rat)) / (q11EdgeS005G021082P03LogDown + (1 : Rat))) = N3.frac (-57682262921) (1041829364855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P03LogDown = ((q11EdgeS005G021082P03LogDown - (1 : Rat)) / (q11EdgeS005G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P03LogDown = N3.frac (-57682262921) (1041829364855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-57682262921 : Int) * 1041829364855 = (-57682262921 : Int) * 1041829364855 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P03LogDown = q11EdgeS005G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P03LogH0 : Rat := ((1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588 : Rat) / 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125)
def q11EdgeS005G021082P03LogH1 : Rat := ((321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143 : Rat) / 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125)
def q11EdgeS005G021082P03LogH2 : Rat := ((177621262294248817313936674405171381848967375164467374061291701832465697248 : Rat) / 886161341194412700455463436368260364811754365238879987457587650053053953125)
def q11EdgeS005G021082P03LogH3 : Rat := ((116911810195721124977201330582972850118010538413903 : Rat) / 816431234912593653347691099406430743106890788583125)
def q11EdgeS005G021082P03LogH4 : Rat := ((11969437871317086143951444 : Rat) / 107455434121943098207931475)
def q11EdgeS005G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P03LogP1 : Rat := ((3327243455687371452241 : Rat) / 1085408425474172709171025)
def q11EdgeS005G021082P03LogP2 : Rat := ((11070549013414441356717904178665901343922081 : Rat) / 1178111450090322732103450359893839456142699550625)
def q11EdgeS005G021082P03LogP3 : Rat := ((36834411755749486559076821305152186994895910973948809415716833521 : Rat) / 1278732094075631602388836127515527221950583499623203445104744083770640625)
def q11EdgeS005G021082P03LogP4 : Rat := ((122557055458411460874291311687274916658508045984532647614282050312546069602359799370561 : Rat) / 1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625)
def q11EdgeS005G021082P03LogP5 : Rat := ((407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201 : Rat) / 1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625)
def q11EdgeS005G021082P03LogP6 : Rat := ((1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441 : Rat) / 1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625)
theorem q11EdgeS005G021082P03LogH6_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 6 0 = q11EdgeS005G021082P03LogH6 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P03LogH5_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 5 1 = q11EdgeS005G021082P03LogH5 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1085408425474172709171025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH6)) = q11EdgeS005G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 5 0 q11EdgeS005G021082P03LogH6 q11EdgeS005G021082P03LogH5 q11EdgeS005G021082P03LogH6_exact hBridge32
theorem q11EdgeS005G021082P03LogH4_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 4 2 = q11EdgeS005G021082P03LogH4 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH4 = N3.frac (11969437871317086143951444) (107455434121943098207931475) := by simp only [q11EdgeS005G021082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11939492680215899800881275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (1 : Int) * (11939492680215899800881275 : Int) = (3327243455687371452241 : Int) * 1085408425474172709171025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH5) = N3.frac (3327243455687371452241) (11939492680215899800881275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11939492680215899800881275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (107455434121943098207931475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11939492680215899800881275 + (3327243455687371452241 : Int) * 9) * (107455434121943098207931475 : Int) = (11969437871317086143951444 : Int) * 9 * 11939492680215899800881275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH5)) = N3.frac (11969437871317086143951444) (107455434121943098207931475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107455434121943098207931475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107455434121943098207931475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11969437871317086143951444 : Int) * 107455434121943098207931475 = (11969437871317086143951444 : Int) * 107455434121943098207931475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH5)) = q11EdgeS005G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 4 1 q11EdgeS005G021082P03LogH5 q11EdgeS005G021082P03LogH4 q11EdgeS005G021082P03LogH5_exact hBridge32
theorem q11EdgeS005G021082P03LogH3_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 3 3 = q11EdgeS005G021082P03LogH3 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH3 = N3.frac (116911810195721124977201330582972850118010538413903) (816431234912593653347691099406430743106890788583125) := by simp only [q11EdgeS005G021082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH4 = N3.frac (11969437871317086143951444) (107455434121943098207931475) := by simp only [q11EdgeS005G021082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107455434121943098207931475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116633033558941950478241585629490106158127255511875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (11969437871317086143951444 : Int) * (116633033558941950478241585629490106158127255511875 : Int) = (39825233825596356994249279068963422840468986004 : Int) * 1085408425474172709171025 * 107455434121943098207931475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH4) = N3.frac (39825233825596356994249279068963422840468986004) (116633033558941950478241585629490106158127255511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116633033558941950478241585629490106158127255511875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (816431234912593653347691099406430743106890788583125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 116633033558941950478241585629490106158127255511875 + (39825233825596356994249279068963422840468986004 : Int) * 7) * (816431234912593653347691099406430743106890788583125 : Int) = (116911810195721124977201330582972850118010538413903 : Int) * 7 * 116633033558941950478241585629490106158127255511875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH4)) = N3.frac (116911810195721124977201330582972850118010538413903) (816431234912593653347691099406430743106890788583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (816431234912593653347691099406430743106890788583125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (816431234912593653347691099406430743106890788583125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116911810195721124977201330582972850118010538413903 : Int) * 816431234912593653347691099406430743106890788583125 = (116911810195721124977201330582972850118010538413903 : Int) * 816431234912593653347691099406430743106890788583125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH4)) = q11EdgeS005G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 3 2 q11EdgeS005G021082P03LogH4 q11EdgeS005G021082P03LogH3 q11EdgeS005G021082P03LogH4_exact hBridge32
theorem q11EdgeS005G021082P03LogH2_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 2 4 = q11EdgeS005G021082P03LogH2 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH2 = N3.frac (177621262294248817313936674405171381848967375164467374061291701832465697248) (886161341194412700455463436368260364811754365238879987457587650053053953125) := by simp only [q11EdgeS005G021082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH3 = N3.frac (116911810195721124977201330582972850118010538413903) (816431234912593653347691099406430743106890788583125) := by simp only [q11EdgeS005G021082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (816431234912593653347691099406430743106890788583125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (116911810195721124977201330582972850118010538413903 : Int) * (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) = (388994055366277222843987131519308886616502116691376569774171821854906623 : Int) * 1085408425474172709171025 * 816431234912593653347691099406430743106890788583125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH3) = N3.frac (388994055366277222843987131519308886616502116691376569774171821854906623) (886161341194412700455463436368260364811754365238879987457587650053053953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 886161341194412700455463436368260364811754365238879987457587650053053953125 + (388994055366277222843987131519308886616502116691376569774171821854906623 : Int) * 5) * (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) = (177621262294248817313936674405171381848967375164467374061291701832465697248 : Int) * 5 * 886161341194412700455463436368260364811754365238879987457587650053053953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH3)) = N3.frac (177621262294248817313936674405171381848967375164467374061291701832465697248) (886161341194412700455463436368260364811754365238879987457587650053053953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (177621262294248817313936674405171381848967375164467374061291701832465697248 : Int) * 886161341194412700455463436368260364811754365238879987457587650053053953125 = (177621262294248817313936674405171381848967375164467374061291701832465697248 : Int) * 886161341194412700455463436368260364811754365238879987457587650053053953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH3)) = q11EdgeS005G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 2 3 q11EdgeS005G021082P03LogH3 q11EdgeS005G021082P03LogH2 q11EdgeS005G021082P03LogH3_exact hBridge32
theorem q11EdgeS005G021082P03LogH1_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 1 5 = q11EdgeS005G021082P03LogH1 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH1 = N3.frac (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143) (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125) := by simp only [q11EdgeS005G021082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH2 = N3.frac (177621262294248817313936674405171381848967375164467374061291701832465697248) (886161341194412700455463436368260364811754365238879987457587650053053953125) := by simp only [q11EdgeS005G021082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (886161341194412700455463436368260364811754365238879987457587650053053953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (177621262294248817313936674405171381848967375164467374061291701832465697248 : Int) * (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) = (590989182559469446561363865218349855104875125106521071299499398897656848913323819039174397132768 : Int) * 1085408425474172709171025 * 886161341194412700455463436368260364811754365238879987457587650053053953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH2) = N3.frac (590989182559469446561363865218349855104875125106521071299499398897656848913323819039174397132768) (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 + (590989182559469446561363865218349855104875125106521071299499398897656848913323819039174397132768 : Int) * 3) * (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) = (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143 : Int) * 3 * 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH2)) = N3.frac (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143) (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143 : Int) * 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 = (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143 : Int) * 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH2)) = q11EdgeS005G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 1 4 q11EdgeS005G021082P03LogH2 q11EdgeS005G021082P03LogH1 q11EdgeS005G021082P03LogH2_exact hBridge32
theorem q11EdgeS005G021082P03LogH0_exact : hsum (q11EdgeS005G021082P03LogY ^ 2) 0 6 = q11EdgeS005G021082P03LogH0 := by
  have hBridge1 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge8 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P03LogH0 = N3.frac (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588) (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125) := by simp only [q11EdgeS005G021082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P03LogH1 = N3.frac (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143) (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125) := by simp only [q11EdgeS005G021082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3327243455687371452241 : Int) * (321206651203195680085943050641987771898049708480375536821361303277953078911234854702960447049867143 : Int) * (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) = (1068732728139088983957236817352059680647623761946513777944748326515788515629231737807373889778335061336948827230019617463 : Int) * 1085408425474172709171025 * 961846986061908631918145060330308266128834500065807047250185411637166266186964592651763817958203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH1) = N3.frac (1068732728139088983957236817352059680647623761946513777944748326515788515629231737807373889778335061336948827230019617463) (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 + (1068732728139088983957236817352059680647623761946513777944748326515788515629231737807373889778335061336948827230019617463 : Int) * 1) * (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) = (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588 : Int) * 1 * 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH1)) = N3.frac (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588) (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588 : Int) * 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 = (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588 : Int) * 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P03LogY ^ 2) * q11EdgeS005G021082P03LogH1)) = q11EdgeS005G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 0 5 q11EdgeS005G021082P03LogH1 q11EdgeS005G021082P03LogH0 q11EdgeS005G021082P03LogH1_exact hBridge32
theorem q11EdgeS005G021082P03LogP0_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P03LogP0 := by
  have hBridge1 : q11EdgeS005G021082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P03LogP1_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P03LogP1 := by
  have hBridge1 : q11EdgeS005G021082P03LogP1 = N3.frac (3327243455687371452241) (1085408425474172709171025) := by simp only [q11EdgeS005G021082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3327243455687371452241 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP0 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3327243455687371452241 : Int) * 1085408425474172709171025 = (3327243455687371452241 : Int) * 1085408425474172709171025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP0 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 0 q11EdgeS005G021082P03LogP0 q11EdgeS005G021082P03LogP1 q11EdgeS005G021082P03LogP0_exact hBridge19
theorem q11EdgeS005G021082P03LogP2_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P03LogP2 := by
  have hBridge1 : q11EdgeS005G021082P03LogP2 = N3.frac (11070549013414441356717904178665901343922081) (1178111450090322732103450359893839456142699550625) := by simp only [q11EdgeS005G021082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP1 = N3.frac (3327243455687371452241) (1085408425474172709171025) := by simp only [q11EdgeS005G021082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1178111450090322732103450359893839456142699550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3327243455687371452241 : Int) * (3327243455687371452241 : Int) * (1178111450090322732103450359893839456142699550625 : Int) = (11070549013414441356717904178665901343922081 : Int) * 1085408425474172709171025 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP1 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (11070549013414441356717904178665901343922081) (1178111450090322732103450359893839456142699550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1178111450090322732103450359893839456142699550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1178111450090322732103450359893839456142699550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11070549013414441356717904178665901343922081 : Int) * 1178111450090322732103450359893839456142699550625 = (11070549013414441356717904178665901343922081 : Int) * 1178111450090322732103450359893839456142699550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP1 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 1 q11EdgeS005G021082P03LogP1 q11EdgeS005G021082P03LogP2 q11EdgeS005G021082P03LogP1_exact hBridge19
theorem q11EdgeS005G021082P03LogP3_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P03LogP3 := by
  have hBridge1 : q11EdgeS005G021082P03LogP3 = N3.frac (36834411755749486559076821305152186994895910973948809415716833521) (1278732094075631602388836127515527221950583499623203445104744083770640625) := by simp only [q11EdgeS005G021082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP2 = N3.frac (11070549013414441356717904178665901343922081) (1178111450090322732103450359893839456142699550625) := by simp only [q11EdgeS005G021082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1178111450090322732103450359893839456142699550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1278732094075631602388836127515527221950583499623203445104744083770640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11070549013414441356717904178665901343922081 : Int) * (3327243455687371452241 : Int) * (1278732094075631602388836127515527221950583499623203445104744083770640625 : Int) = (36834411755749486559076821305152186994895910973948809415716833521 : Int) * 1178111450090322732103450359893839456142699550625 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP2 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (36834411755749486559076821305152186994895910973948809415716833521) (1278732094075631602388836127515527221950583499623203445104744083770640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1278732094075631602388836127515527221950583499623203445104744083770640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1278732094075631602388836127515527221950583499623203445104744083770640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36834411755749486559076821305152186994895910973948809415716833521 : Int) * 1278732094075631602388836127515527221950583499623203445104744083770640625 = (36834411755749486559076821305152186994895910973948809415716833521 : Int) * 1278732094075631602388836127515527221950583499623203445104744083770640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP2 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 2 q11EdgeS005G021082P03LogP2 q11EdgeS005G021082P03LogP3 q11EdgeS005G021082P03LogP2_exact hBridge19
theorem q11EdgeS005G021082P03LogP4_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P03LogP4 := by
  have hBridge1 : q11EdgeS005G021082P03LogP4 = N3.frac (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561) (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625) := by simp only [q11EdgeS005G021082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP3 = N3.frac (36834411755749486559076821305152186994895910973948809415716833521) (1278732094075631602388836127515527221950583499623203445104744083770640625) := by simp only [q11EdgeS005G021082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1278732094075631602388836127515527221950583499623203445104744083770640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36834411755749486559076821305152186994895910973948809415716833521 : Int) * (3327243455687371452241 : Int) * (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 : Int) = (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561 : Int) * 1278732094075631602388836127515527221950583499623203445104744083770640625 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP3 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561) (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561 : Int) * 1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 = (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561 : Int) * 1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP3 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 3 q11EdgeS005G021082P03LogP3 q11EdgeS005G021082P03LogP4 q11EdgeS005G021082P03LogP3_exact hBridge19
theorem q11EdgeS005G021082P03LogP5_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P03LogP5 := by
  have hBridge1 : q11EdgeS005G021082P03LogP5 = N3.frac (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201) (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625) := by simp only [q11EdgeS005G021082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP4 = N3.frac (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561) (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625) := by simp only [q11EdgeS005G021082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122557055458411460874291311687274916658508045984532647614282050312546069602359799370561 : Int) * (3327243455687371452241 : Int) * (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 : Int) = (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201 : Int) * 1387946588833922989780873102929737757761665945260904830086847635840066762174552081748576937890625 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP4 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201) (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201 : Int) * 1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 = (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201 : Int) * 1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP4 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 4 q11EdgeS005G021082P03LogP4 q11EdgeS005G021082P03LogP5 q11EdgeS005G021082P03LogP4_exact hBridge19
theorem q11EdgeS005G021082P03LogP6_exact : (q11EdgeS005G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P03LogP6 := by
  have hBridge1 : q11EdgeS005G021082P03LogP6 = N3.frac (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441) (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625) := by simp only [q11EdgeS005G021082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P03LogP5 = N3.frac (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201) (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625) := by simp only [q11EdgeS005G021082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge10 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge9.trans hBridge8
  have hInt11 : (1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (407777160722313779083803406414930443693862301570246201645212731040705371406339914815602927622194912272877201 : Int) * (3327243455687371452241 : Int) * (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 : Int) = (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441 : Int) * 1506488921628477333121412550292927140243824770707768243338055778993851913548863214411907649612401056831197772755869140625 * 1085408425474172709171025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P03LogP5 * (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441) (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441 : Int) * 1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 = (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441 : Int) * 1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P03LogP5 * (q11EdgeS005G021082P03LogY ^ 2)) = q11EdgeS005G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03LogY ^ 2) 5 q11EdgeS005G021082P03LogP5 q11EdgeS005G021082P03LogP6 q11EdgeS005G021082P03LogP5_exact hBridge19
def q11EdgeS005G021082P03LogPositive : QI := ⟨((-121876472201 : Rat) / 1099511627776), ((-121876472199 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P03LogPositive_exact : logPos q11EdgeS005G021082P03LogArgument q11EdgeS005G021082P03LogK = q11EdgeS005G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P03LogArgument q11EdgeS005G021082P03LogK q11EdgeS005G021082P03LogDown q11EdgeS005G021082P03LogUp q11EdgeS005G021082P03LogY q11EdgeS005G021082P03LogH0 q11EdgeS005G021082P03LogP6 q11EdgeS005G021082P03LogPositive
    q11EdgeS005G021082P03LogDown_exact q11EdgeS005G021082P03LogUp_exact q11EdgeS005G021082P03LogY_exact q11EdgeS005G021082P03LogH0_exact q11EdgeS005G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03LogDown = N3.frac (492073550967) (549755813888) := by simp only [q11EdgeS005G021082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P03LogUp = N3.frac (984147101935) (1099511627776) := by simp only [q11EdgeS005G021082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P03LogY = N3.frac (-57682262921) (1041829364855) := by simp only [q11EdgeS005G021082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P03LogH0 = N3.frac (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588) (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125) := by simp only [q11EdgeS005G021082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P03LogP6 = N3.frac (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441) (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625) := by simp only [q11EdgeS005G021082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (492073550967 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1041829364855 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-57682262921 : Int) * 1 < (0 : Int) * 1041829364855 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P03LogY) = N3.frac (57682262921) (1041829364855) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57682262921) (1041829364855))
  have hInt18 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-57682262921 : Int) * (1045065555416673880837096134170350567869618189862429906411217403169255164604991439325259375071172267445357005347047334070588 : Int) * (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) = (-60281746137225478501758802781366853658596971275528778681545265793299835068482249312113830109375511818466811783137587174891778189067548 : Int) * 1041829364855 * 1043996822688534791853138897352998508188970566100483392633272654842739376089362207587452001181393932384020056519817314453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0) = N3.frac (-60281746137225478501758802781366853658596971275528778681545265793299835068482249312113830109375511818466811783137587174891778189067548) (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-60281746137225478501758802781366853658596971275528778681545265793299835068482249312113830109375511818466811783137587174891778189067548 : Int) * (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) = (-120563492274450957003517605562733707317193942551057557363090531586599670136964498624227660218751023636933623566275174349783556378135096 : Int) * 1 * 1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) = N3.frac (-120563492274450957003517605562733707317193942551057557363090531586599670136964498624227660218751023636933623566275174349783556378135096) (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1703553295651008277512182955948081765692211041077723869074003833234451244904170955037616529665941323355456426047492758111699610928173636481121468275146484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57682262921 : Int) * (1356773889392095973069309267363301130969822841077690507811267117738646283975920017504057516571071950679909170878938650726829257441 : Int) * (1703553295651008277512182955948081765692211041077723869074003833234451244904170955037616529665941323355456426047492758111699610928173636481121468275146484375 : Int) = (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1041829364855 * 1635155768419049950596223786401465286707889547392790040474582312337938065503818827889987780974084514882817380277528727798857230770230722900390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) = N3.frac (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161) (1703553295651008277512182955948081765692211041077723869074003833234451244904170955037616529665941323355456426047492758111699610928173636481121468275146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1041829364855 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-57682262921 : Int) * (-57682262921 : Int) * (1085408425474172709171025 : Int) = (3327243455687371452241 : Int) * 1041829364855 * 1041829364855 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) = N3.frac (3327243455687371452241) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P03LogY ^ 2) = (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogY) := pow_two q11EdgeS005G021082P03LogY
  have hBridge39 : (q11EdgeS005G021082P03LogY ^ 2) = N3.frac (3327243455687371452241) (1085408425474172709171025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1085408425474172709171025 - (3327243455687371452241 : Int) * 1) * (1085408425474172709171025 : Int) = (1082081182018485337718784 : Int) * 1 * 1085408425474172709171025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2)) = N3.frac (1082081182018485337718784) (1085408425474172709171025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1703553295651008277512182955948081765692211041077723869074003833234451244904170955037616529665941323355456426047492758111699610928173636481121468275146484375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1085408425474172709171025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1698331172419476070787341811193717498934515316447360619023066253225516735661558018462511945969815364957757711065759219264756524923286339093056716800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1082081182018485337718784 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1085408425474172709171025 * (1698331172419476070787341811193717498934515316447360619023066253225516735661558018462511945969815364957757711065759219264756524923286339093056716800000000000 : Int) = (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1703553295651008277512182955948081765692211041077723869074003833234451244904170955037616529665941323355456426047492758111699610928173636481121468275146484375 * (1082081182018485337718784 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))) = N3.frac (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161) (1698331172419476070787341811193717498934515316447360619023066253225516735661558018462511945969815364957757711065759219264756524923286339093056716800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1698331172419476070787341811193717498934515316447360619023066253225516735661558018462511945969815364957757711065759219264756524923286339093056716800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * (849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 : Int) = (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1 * 1698331172419476070787341811193717498934515316447360619023066253225516735661558018462511945969815364957757711065759219264756524923286339093056716800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2)))) = N3.frac (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161) (849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((984147101935 : Int) * 549755813888 - (492073550967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (984147101934 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (492073550967 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (984147101934 : Int) = (1 : Int) * 1099511627776 * (492073550967 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) / q11EdgeS005G021082P03LogDown) = N3.frac (1) (984147101934) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-120563492274450957003517605562733707317193942551057557363090531586599670136964498624227660218751023636933623566275174349783556378135096 : Int) * 849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 - (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875) * (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Int) = (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547 : Int) * 1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 * 849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) = N3.frac (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547) (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547 : Int) * 1 + (0 : Int) * 39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000) * (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Int) = (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547 : Int) * 39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogK : Rat) * L2.lo)) = N3.frac (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547) (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-120563492274450957003517605562733707317193942551057557363090531586599670136964498624227660218751023636933623566275174349783556378135096 : Int) * 849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 + (78261788212262652777849232515911820263097976835834542859035514131562457914918647682535967855158886641926865507038055912653952976386957645161 : Int) * 1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875) * (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) = (-21743247704769051392634713041712900811511934840487875561731130097072103158158860743381342090531262178148931317936604956522952581520268088921299532744252108353 : Int) * 1087666546692234255686925325867369476516277721196756407055598035934850804099479202452875780258610350219194431435622474437331030419921875 * 849165586209738035393670905596858749467257658223680309511533126612758367830779009231255972984907682478878855532879609632378262461643169546528358400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) = N3.frac (-21743247704769051392634713041712900811511934840487875561731130097072103158158860743381342090531262178148931317936604956522952581520268088921299532744252108353) (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (984147101934 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-21743247704769051392634713041712900811511934840487875561731130097072103158158860743381342090531262178148931317936604956522952581520268088921299532744252108353 : Int) * 984147101934 + (1 : Int) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000) * (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) = (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353 : Int) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 * 984147101934 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) / q11EdgeS005G021082P03LogDown)) = N3.frac (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353) (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353 : Int) * 1 + (0 : Int) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000) * (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Int) = (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353 : Int) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) / q11EdgeS005G021082P03LogDown)) + ((q11EdgeS005G021082P03LogK : Rat) * L2.hi)) = N3.frac (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353) (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 : Nat) := by decide +kernel
  have hInt114 : (-121876472201 : Int) * 39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 ≤ (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-4348649540953817509916173421411696835571471438349767422599285650526180806513277905047379756589298301953216080268446705346963366620419947009514924703736834547 : Int) * 1099511627776 < ((-121876472201 : Int)+1) * 39231450082889897235187595838574874225387303809934030299432830449509436593781990226484025951902734930524203125619037965015875725727914433049610158080000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogK : Rat) * L2.lo))) = N3.frac (-121876472201) 1099511627776 := root129_rdn_cert (-121876472201 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 : Nat) := by decide +kernel
  have hInt118 : ((-121876472199 : Int)-1) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 < (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-21743247704569734390096199842551460969831103065119937307898875174423260183521548018464155278577458894634852859201733638571749899616868290428305587144252108353 : Int) * 1099511627776 ≤ (-121876472199 : Int) * 196157250414449486175937979192874371126936519049670151497164152247547182968909951132420129759513674652621015628095189825079378628639572165248050790400000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) / q11EdgeS005G021082P03LogDown)) + ((q11EdgeS005G021082P03LogK : Rat) * L2.hi))) = N3.frac (-121876472199) 1099511627776 := root129_rup_cert (-121876472199 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P03LogPositive.lo = N3.frac (-121876472201) (1099511627776) := by simp only [q11EdgeS005G021082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P03LogPositive.hi = N3.frac (-121876472199) (1099511627776) := by simp only [q11EdgeS005G021082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-121876472201 : Int) * 1099511627776 = (-121876472201 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogK : Rat) * L2.lo))) = q11EdgeS005G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-121876472199 : Int) * 1099511627776 = (-121876472199 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P03LogY * q11EdgeS005G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P03LogY) * q11EdgeS005G021082P03LogP6) / ((1 : Rat) - (q11EdgeS005G021082P03LogY ^ 2))))) + ((q11EdgeS005G021082P03LogUp - q11EdgeS005G021082P03LogDown) / q11EdgeS005G021082P03LogDown)) + ((q11EdgeS005G021082P03LogK : Rat) * L2.hi))) = q11EdgeS005G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P03LogValue : QI := ⟨((-121876472201 : Rat) / 1099511627776), ((-121876472199 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P03LogValue_exact : logI q11EdgeS005G021082P03LogArgument = q11EdgeS005G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P03LogArgument q11EdgeS005G021082P03LogK q11EdgeS005G021082P03LogPositive q11EdgeS005G021082P03LogValue q11EdgeS005G021082P03LogK_exact q11EdgeS005G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03LogArgument = N3.frac (37786911169001785873743374075763212851762081) (42216400501915873810631127993074281126562500) := by simp only [q11EdgeS005G021082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (42216400501915873810631127993074281126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 42216400501915873810631127993074281126562500 < (37786911169001785873743374075763212851762081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P03LogPositive.lo = N3.frac (-121876472201) (1099511627776) := by simp only [q11EdgeS005G021082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P03LogPositive.hi = N3.frac (-121876472199) (1099511627776) := by simp only [q11EdgeS005G021082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P03LogValue.lo = N3.frac (-121876472201) (1099511627776) := by simp only [q11EdgeS005G021082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P03LogValue.hi = N3.frac (-121876472199) (1099511627776) := by simp only [q11EdgeS005G021082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-121876472201 : Int) * 1099511627776 = (-121876472201 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P03LogPositive.lo = q11EdgeS005G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-121876472199 : Int) * 1099511627776 = (-121876472199 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P03LogPositive.hi = q11EdgeS005G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P03AtanMagnitude : Rat := ((1841046037589256572241 : Rat) / 5864934838212500000000)
def q11EdgeS005G021082P03AtanReduced : Rat := ((1841046037589256572241 : Rat) / 5864934838212500000000)
def q11EdgeS005G021082P03AtanRatio : Rat := ((1499249312144526288964 : Rat) / 25300785390439256572241)
def q11EdgeS005G021082P03AtanDown : Rat := ((32576894871 : Rat) / 549755813888)
def q11EdgeS005G021082P03AtanUp : Rat := ((65153789743 : Rat) / 1099511627776)
def q11EdgeS005G021082P03AtanIndex : Nat := 1
theorem q11EdgeS005G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P03AtanArgument = q11EdgeS005G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P03AtanArgument = N3.frac (-1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1841046037589256572241 : Int) * 1 < (0 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P03AtanArgument) = N3.frac (1841046037589256572241) (5864934838212500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1841046037589256572241) (5864934838212500000000))
  have hBridge8 : q11EdgeS005G021082P03AtanMagnitude = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1841046037589256572241 : Int) * 5864934838212500000000 = (1841046037589256572241 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P03AtanArgument) = q11EdgeS005G021082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P03AtanMagnitude = q11EdgeS005G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P03AtanMagnitude = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1841046037589256572241 : Int) * 1 ≤ (1 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P03AtanReduced = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1841046037589256572241 : Int) * 5864934838212500000000 = (1841046037589256572241 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P03AtanMagnitude = q11EdgeS005G021082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P03AtanIndex_exact : atIdx q11EdgeS005G021082P03AtanReduced = q11EdgeS005G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P03AtanReduced = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 5864934838212500000000 ≤ (1841046037589256572241 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1841046037589256572241 : Int) * 8 < (3 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G021082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G021082P03AtanIndex]
theorem q11EdgeS005G021082P03AtanRatio_exact : (q11EdgeS005G021082P03AtanReduced - (q11EdgeS005G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P03AtanReduced * ((q11EdgeS005G021082P03AtanIndex : Rat) / 4)) = q11EdgeS005G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P03AtanReduced = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G021082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G021082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1841046037589256572241 : Int) * 4 - (1 : Int) * 5864934838212500000000) * (5864934838212500000000 : Int) = (374812328036131572241 : Int) * 5864934838212500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P03AtanReduced - ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (374812328036131572241) (5864934838212500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1841046037589256572241 : Int) * (1 : Int) * (23459739352850000000000 : Int) = (1841046037589256572241 : Int) * 5864934838212500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P03AtanReduced * ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1841046037589256572241) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 23459739352850000000000 + (1841046037589256572241 : Int) * 1) * (23459739352850000000000 : Int) = (25300785390439256572241 : Int) * 1 * 23459739352850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P03AtanReduced * ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (25300785390439256572241) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5864934838212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25300785390439256572241 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25300785390439256572241 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (374812328036131572241 : Int) * 23459739352850000000000 * (25300785390439256572241 : Int) = (1499249312144526288964 : Int) * 5864934838212500000000 * (25300785390439256572241 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P03AtanReduced - ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P03AtanReduced * ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1499249312144526288964) (25300785390439256572241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P03AtanRatio = N3.frac (1499249312144526288964) (25300785390439256572241) := by simp only [q11EdgeS005G021082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (25300785390439256572241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (25300785390439256572241 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1499249312144526288964 : Int) * 25300785390439256572241 = (1499249312144526288964 : Int) * 25300785390439256572241 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P03AtanReduced - ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P03AtanReduced * ((q11EdgeS005G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P03AtanDown_exact : rdn q11EdgeS005G021082P03AtanRatio = q11EdgeS005G021082P03AtanDown := by
  have hBridge1 : q11EdgeS005G021082P03AtanRatio = N3.frac (1499249312144526288964) (25300785390439256572241) := by simp only [q11EdgeS005G021082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25300785390439256572241 : Nat) := by decide +kernel
  have hInt3 : (65153789742 : Int) * 25300785390439256572241 ≤ (1499249312144526288964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1499249312144526288964 : Int) * 1099511627776 < ((65153789742 : Int)+1) * 25300785390439256572241 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P03AtanRatio) = N3.frac (65153789742) 1099511627776 := root129_rdn_cert (65153789742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65153789742 : Int) * 549755813888 = (32576894871 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P03AtanRatio) = q11EdgeS005G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P03AtanUp_exact : rup q11EdgeS005G021082P03AtanRatio = q11EdgeS005G021082P03AtanUp := by
  have hBridge1 : q11EdgeS005G021082P03AtanRatio = N3.frac (1499249312144526288964) (25300785390439256572241) := by simp only [q11EdgeS005G021082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25300785390439256572241 : Nat) := by decide +kernel
  have hInt3 : ((65153789743 : Int)-1) * 25300785390439256572241 < (1499249312144526288964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1499249312144526288964 : Int) * 1099511627776 ≤ (65153789743 : Int) * 25300785390439256572241 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P03AtanRatio) = N3.frac (65153789743) 1099511627776 := root129_rup_cert (65153789743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P03AtanUp = N3.frac (65153789743) (1099511627776) := by simp only [q11EdgeS005G021082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65153789743 : Int) * 1099511627776 = (65153789743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P03AtanRatio) = q11EdgeS005G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P03AtanH0 : Rat := ((969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G021082P03AtanH1 : Rat := ((3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G021082P03AtanH2 : Rat := ((2120420747184105925764665696627532624814462651443972336346739845430267213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G021082P03AtanH3 : Rat := ((1002046113257356497973327389637759712154322264551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G021082P03AtanH4 : Rat := ((3314994717225304555482215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P03AtanP1 : Rat := ((1061254079436186106641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G021082P03AtanP2 : Rat := ((1126260221119946810942038796904633824302881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G021082P03AtanP3 : Rat := ((1195248254170244562290221865921107220379405742696031109349532721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G021082P03AtanP4 : Rat := ((1268462085677151484614038904639939211824210349753394033671905469215407770585624900161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G021082P03AtanP5 : Rat := ((1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G021082P03AtanP6 : Rat := ((1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G021082P03AtanH6_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 6 0 = q11EdgeS005G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P03AtanH5_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 5 1 = q11EdgeS005G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1061254079436186106641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH6)) = q11EdgeS005G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 5 0 q11EdgeS005G021082P03AtanH6 q11EdgeS005G021082P03AtanH5 q11EdgeS005G021082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_782ccfbb50e60d07 : q11EdgeS005G021082P03AtanH4 = N3.frac (3314994717225304555482215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanH4_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 4 2 = q11EdgeS005G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH4 = N3.frac (3314994717225304555482215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_782ccfbb50e60d07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1061254079436186106641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1061254079436186106641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH5) = N3.frac (-1061254079436186106641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1061254079436186106641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314994717225304555482215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH5)) = N3.frac (3314994717225304555482215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314994717225304555482215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314994717225304555482215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH5)) = q11EdgeS005G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 4 1 q11EdgeS005G021082P03AtanH5 q11EdgeS005G021082P03AtanH4 q11EdgeS005G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4168922c832c9dab : q11EdgeS005G021082P03AtanH3 = N3.frac (1002046113257356497973327389637759712154322264551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanH3_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 3 3 = q11EdgeS005G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH3 = N3.frac (1002046113257356497973327389637759712154322264551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4168922c832c9dab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH4 = N3.frac (3314994717225304555482215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_782ccfbb50e60d07
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1061254079436186106641 : Int) * (3314994717225304555482215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-390894629662751184529418979240694837018765535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH4) = N3.frac (-390894629662751184529418979240694837018765535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-390894629662751184529418979240694837018765535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002046113257356497973327389637759712154322264551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH4)) = N3.frac (1002046113257356497973327389637759712154322264551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002046113257356497973327389637759712154322264551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002046113257356497973327389637759712154322264551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH4)) = q11EdgeS005G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 3 2 q11EdgeS005G021082P03AtanH4 q11EdgeS005G021082P03AtanH3 q11EdgeS005G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5f9fffd918e6f4e : q11EdgeS005G021082P03AtanH2 = N3.frac (2120420747184105925764665696627532624814462651443972336346739845430267213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanH2_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 2 4 = q11EdgeS005G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH2 = N3.frac (2120420747184105925764665696627532624814462651443972336346739845430267213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f9fffd918e6f4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH3 = N3.frac (1002046113257356497973327389637759712154322264551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4168922c832c9dab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1061254079436186106641 : Int) * (1002046113257356497973327389637759712154322264551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1063425525477544153047821790758242908095782396901344528663523099983191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH3) = N3.frac (-1063425525477544153047821790758242908095782396901344528663523099983191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1063425525477544153047821790758242908095782396901344528663523099983191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120420747184105925764665696627532624814462651443972336346739845430267213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH3)) = N3.frac (2120420747184105925764665696627532624814462651443972336346739845430267213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120420747184105925764665696627532624814462651443972336346739845430267213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120420747184105925764665696627532624814462651443972336346739845430267213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH3)) = q11EdgeS005G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 2 3 q11EdgeS005G021082P03AtanH3 q11EdgeS005G021082P03AtanH2 q11EdgeS005G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5da53b8cd7cae2f : q11EdgeS005G021082P03AtanH1 = N3.frac (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanH1_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 1 5 = q11EdgeS005G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH1 = N3.frac (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5da53b8cd7cae2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH2 = N3.frac (2120420747184105925764665696627532624814462651443972336346739845430267213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f9fffd918e6f4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1061254079436186106641 : Int) * (2120420747184105925764665696627532624814462651443972336346739845430267213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2250305168070258247840857992413172042808816606582098730832989749453093576427742218098743861533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH2) = N3.frac (-2250305168070258247840857992413172042808816606582098730832989749453093576427742218098743861533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2250305168070258247840857992413172042808816606582098730832989749453093576427742218098743861533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH2)) = N3.frac (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH2)) = q11EdgeS005G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 1 4 q11EdgeS005G021082P03AtanH2 q11EdgeS005G021082P03AtanH1 q11EdgeS005G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62b98d009e178d1c : q11EdgeS005G021082P03AtanH0 = N3.frac (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanH0_exact : hsum (-q11EdgeS005G021082P03AtanDown ^ 2) 0 6 = q11EdgeS005G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge8 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (-1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P03AtanH0 = N3.frac (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62b98d009e178d1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P03AtanH1 = N3.frac (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5da53b8cd7cae2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1061254079436186106641 : Int) * (3205573337736220403858365538816813468723297148255688533610669073765525853745508225528674094472361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1133975927201478361125691702982673748746349348515920799759346032769733471750742795913879378118539127061791454591016467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH1) = N3.frac (-1133975927201478361125691702982673748746349348515920799759346032769733471750742795913879378118539127061791454591016467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1133975927201478361125691702982673748746349348515920799759346032769733471750742795913879378118539127061791454591016467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH1)) = N3.frac (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P03AtanDown ^ 2)) * q11EdgeS005G021082P03AtanH1)) = q11EdgeS005G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P03AtanDown ^ 2) 0 5 q11EdgeS005G021082P03AtanH1 q11EdgeS005G021082P03AtanH0 q11EdgeS005G021082P03AtanH1_exact hBridge33
theorem q11EdgeS005G021082P03AtanP0_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e66dbeb9b588bf6 : q11EdgeS005G021082P03AtanP1 = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP1_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP1 = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e66dbeb9b588bf6
  have hBridge2 : q11EdgeS005G021082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP0 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1061254079436186106641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1061254079436186106641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP0 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 0 q11EdgeS005G021082P03AtanP0 q11EdgeS005G021082P03AtanP1 q11EdgeS005G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b09f0384f8e0715 : q11EdgeS005G021082P03AtanP2 = N3.frac (1126260221119946810942038796904633824302881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP2_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP2 = N3.frac (1126260221119946810942038796904633824302881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b09f0384f8e0715
  have hBridge2 : q11EdgeS005G021082P03AtanP1 = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e66dbeb9b588bf6
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1061254079436186106641 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1126260221119946810942038796904633824302881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP1 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1126260221119946810942038796904633824302881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126260221119946810942038796904633824302881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1126260221119946810942038796904633824302881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP1 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 1 q11EdgeS005G021082P03AtanP1 q11EdgeS005G021082P03AtanP2 q11EdgeS005G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_995a6d69d458549c : q11EdgeS005G021082P03AtanP3 = N3.frac (1195248254170244562290221865921107220379405742696031109349532721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP3_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP3 = N3.frac (1195248254170244562290221865921107220379405742696031109349532721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_995a6d69d458549c
  have hBridge2 : q11EdgeS005G021082P03AtanP2 = N3.frac (1126260221119946810942038796904633824302881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b09f0384f8e0715
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1126260221119946810942038796904633824302881 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1195248254170244562290221865921107220379405742696031109349532721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP2 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1195248254170244562290221865921107220379405742696031109349532721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1195248254170244562290221865921107220379405742696031109349532721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1195248254170244562290221865921107220379405742696031109349532721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP2 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 2 q11EdgeS005G021082P03AtanP2 q11EdgeS005G021082P03AtanP3 q11EdgeS005G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50e11f8da999f607 : q11EdgeS005G021082P03AtanP4 = N3.frac (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP4_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP4 = N3.frac (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50e11f8da999f607
  have hBridge2 : q11EdgeS005G021082P03AtanP3 = N3.frac (1195248254170244562290221865921107220379405742696031109349532721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_995a6d69d458549c
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1195248254170244562290221865921107220379405742696031109349532721 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP3 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP3 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 3 q11EdgeS005G021082P03AtanP3 q11EdgeS005G021082P03AtanP4 q11EdgeS005G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58ff04f95703e969 : q11EdgeS005G021082P03AtanP5 = N3.frac (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP5_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP5 = N3.frac (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58ff04f95703e969
  have hBridge2 : q11EdgeS005G021082P03AtanP4 = N3.frac (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50e11f8da999f607
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1268462085677151484614038904639939211824210349753394033671905469215407770585624900161 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP4 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP4 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 4 q11EdgeS005G021082P03AtanP4 q11EdgeS005G021082P03AtanP5 q11EdgeS005G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8acebb41c9d20154 : q11EdgeS005G021082P03AtanP6 = N3.frac (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanP6_exact : (q11EdgeS005G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P03AtanP6 = N3.frac (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8acebb41c9d20154
  have hBridge2 : q11EdgeS005G021082P03AtanP5 = N3.frac (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_58ff04f95703e969
  have hBridge3 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576894871 : Int) * (32576894871 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1061254079436186106641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P03AtanDown ^ 2) = (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanDown) := pow_two q11EdgeS005G021082P03AtanDown
  have hBridge10 : (q11EdgeS005G021082P03AtanDown ^ 2) = N3.frac (1061254079436186106641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1346160563035010028720793804378798159245487619386318566091722864930167329983153640480790452442250924069201 : Int) * (1061254079436186106641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P03AtanP5 * (q11EdgeS005G021082P03AtanDown ^ 2)) = N3.frac (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P03AtanP5 * (q11EdgeS005G021082P03AtanDown ^ 2)) = q11EdgeS005G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P03AtanDown ^ 2) 5 q11EdgeS005G021082P03AtanP5 q11EdgeS005G021082P03AtanP6 q11EdgeS005G021082P03AtanP5_exact hBridge19
def q11EdgeS005G021082P03AtanSeries : QI := ⟨((124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641 : Rat) / (5005 * 2 ^ 507)), ((124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G021082P03AtanShifted : QI := ⟨((60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Rat) / (477313995361328125 * 2 ^ 507)), ((60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G021082P03AtanPositive : QI := ⟨((60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Rat) / (477313995361328125 * 2 ^ 507)), ((60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G021082P03AtanValue : QI := ⟨((-41804322305 : Rat) / 137438953472), ((-167217289219 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e389cb34d8ff014e : q11EdgeS005G021082P03AtanSeries.lo = N3.frac (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14210921a7eae571 : q11EdgeS005G021082P03AtanSeries.hi = N3.frac (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanSeries_exact : atser q11EdgeS005G021082P03AtanRatio = q11EdgeS005G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P03AtanRatio q11EdgeS005G021082P03AtanDown q11EdgeS005G021082P03AtanUp q11EdgeS005G021082P03AtanH0 q11EdgeS005G021082P03AtanP6 q11EdgeS005G021082P03AtanSeries
    q11EdgeS005G021082P03AtanDown_exact q11EdgeS005G021082P03AtanUp_exact q11EdgeS005G021082P03AtanH0_exact q11EdgeS005G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03AtanDown = N3.frac (32576894871) (549755813888) := by simp only [q11EdgeS005G021082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P03AtanUp = N3.frac (65153789743) (1099511627776) := by simp only [q11EdgeS005G021082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P03AtanH0 = N3.frac (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62b98d009e178d1c
  have hBridge7 : q11EdgeS005G021082P03AtanP6 = N3.frac (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8acebb41c9d20154
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (32576894871 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (32576894871 : Int) * (969731456751958489429429856364555970408418426275752685098486603447844850977940526669333641142245782262413522226568929773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (31590839719710234833498501204256770098590434006164459278849366361722307841827030077397253807114581205605801848303757868250002894283 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) = N3.frac (31590839719710234833498501204256770098590434006164459278849366361722307841827030077397253807114581205605801848303757868250002894283) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32576894871 : Int) * (1428618389097017547689747064019040246787907845065796817905957947590388565247008808257944479358835743910909139981008301049663841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) = N3.frac (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat)) = N3.frac (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31590839719710234833498501204256770098590434006164459278849366361722307841827030077397253807114581205605801848303757868250002894283 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) - ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat))) = N3.frac (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31590839719710234833498501204256770098590434006164459278849366361722307841827030077397253807114581205605801848303757868250002894283 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (46539951072390913270731119029129180861927569302744619014768722423199016060092330093830053954627621514342765443194330359873217898147059511 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124120690851511520878283955983431810871484257335325785955454175505948240742619310142417604070701984884896665842438054442844747236898716195249412668992285111 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) + ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat))) = N3.frac (124120690851511520878283955983431810871484257335325785955454175505948240742619310142417604070701984884896665842438054442844747236898716195249412668992285111) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((65153789743 : Int) * 549755813888 - (32576894871 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P03AtanUp - q11EdgeS005G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((124120690851511520878283955983431810871484257335325785955454175505948240742619310142417604070701984884896665842438054442844747236898716195249412668992285111 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) + ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P03AtanUp - q11EdgeS005G021082P03AtanDown)) = N3.frac (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P03AtanSeries.lo = N3.frac (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e389cb34d8ff014e
  have hBridge52 : q11EdgeS005G021082P03AtanSeries.hi = N3.frac (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14210921a7eae571
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) - ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat))) = q11EdgeS005G021082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanH0) + ((q11EdgeS005G021082P03AtanDown * q11EdgeS005G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P03AtanUp - q11EdgeS005G021082P03AtanDown)) = q11EdgeS005G021082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_81a9d15230ca211b : q11EdgeS005G021082P03AtanShifted.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e457adf7ac39d7f : q11EdgeS005G021082P03AtanShifted.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanShifted_exact : atanS q11EdgeS005G021082P03AtanReduced = q11EdgeS005G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P03AtanReduced q11EdgeS005G021082P03AtanRatio q11EdgeS005G021082P03AtanIndex q11EdgeS005G021082P03AtanSeries q11EdgeS005G021082P03AtanShifted
    q11EdgeS005G021082P03AtanIndex_exact q11EdgeS005G021082P03AtanRatio_exact q11EdgeS005G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P03AtanSeries.lo = N3.frac (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e389cb34d8ff014e
  have hBridge9 : q11EdgeS005G021082P03AtanSeries.hi = N3.frac (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14210921a7eae571
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (124120690851511485042521630242428592408522604905856522271225812392591599370703044279175237799607812635755120779169488398915355977264339092871631095756461641 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G021082P03AtanSeries.lo) = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (124120690853418790347806849186320591893837137872468331573622898724948494720027145292905021908678319363147737292102963352788917176790283226288821588420749751 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G021082P03AtanSeries.hi) = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P03AtanShifted.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81a9d15230ca211b
  have hBridge21 : q11EdgeS005G021082P03AtanShifted.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e457adf7ac39d7f
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G021082P03AtanSeries.lo) = q11EdgeS005G021082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G021082P03AtanSeries.hi) = q11EdgeS005G021082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a2784cbb7b9ab17 : q11EdgeS005G021082P03AtanPositive.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_900e1ebf9569b19e : q11EdgeS005G021082P03AtanPositive.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P03AtanPositive_exact : atanP q11EdgeS005G021082P03AtanMagnitude = q11EdgeS005G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P03AtanMagnitude q11EdgeS005G021082P03AtanReduced q11EdgeS005G021082P03AtanShifted q11EdgeS005G021082P03AtanPositive
    q11EdgeS005G021082P03AtanReduced_exact q11EdgeS005G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03AtanMagnitude = N3.frac (1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1841046037589256572241 : Int) * 1 ≤ (1 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P03AtanShifted.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81a9d15230ca211b
  have hBridge10 : q11EdgeS005G021082P03AtanShifted.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e457adf7ac39d7f
  have hBridge11 : q11EdgeS005G021082P03AtanPositive.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a2784cbb7b9ab17
  have hBridge12 : q11EdgeS005G021082P03AtanPositive.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_900e1ebf9569b19e
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P03AtanShifted.lo = q11EdgeS005G021082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P03AtanShifted.hi = q11EdgeS005G021082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P03AtanValue_exact : atanI q11EdgeS005G021082P03AtanArgument = q11EdgeS005G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P03AtanArgument q11EdgeS005G021082P03AtanMagnitude q11EdgeS005G021082P03AtanPositive q11EdgeS005G021082P03AtanValue
    q11EdgeS005G021082P03AtanMagnitude_exact q11EdgeS005G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03AtanArgument = N3.frac (-1841046037589256572241) (5864934838212500000000) := by simp only [q11EdgeS005G021082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (5864934838212500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1841046037589256572241 : Int) * 1 < (0 : Int) * 5864934838212500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P03AtanPositive.lo = N3.frac (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a2784cbb7b9ab17
  have hBridge10 : q11EdgeS005G021082P03AtanPositive.hi = N3.frac (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_900e1ebf9569b19e
  have hBridge11 : (-q11EdgeS005G021082P03AtanPositive.hi) = N3.frac (-60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-334434578440 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158123684903991039229115853451733918748561577535801444124983027009947953685955379820956043530422199209721731311872900742024522767146878622381918894726913694558287942385664 rfl
  have hInt14 : (-60830770588861773611656795706373767230398782444602312575346979303475035197407015344739265309516194385879653975592669150588512715365578846408669540756938592688523464226311 : Int) * 1099511627776 < ((-334434578440 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41868014223452687082114791477735487462916613875887267683658004451491861389794084866431246656237350430661421203488893147149456346771046087480254940537086305441712057614335 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P03AtanPositive.hi)) = N3.frac (-334434578440) 1099511627776 := root129_rdn_cert (-334434578440 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P03AtanPositive.lo) = N3.frac (-60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-334434578438 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158127442995809084147542314534182177329228216302294555188469103077241900116740763830027756885186335655247146729868948581246012906725530755328449051807656243000282963771391 rfl
  have hInt19 : (-60830770588679878802937222793969023259477739748473174053756820320901435057522710098591728228777374487171934857776811317455973987589537405330494913535697581411194136087033 : Int) * 1099511627776 ≤ (-334434578438 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41864256131634642163688330395287228882249975109394156620171928384197914959008700857359533301473213985136005785492845307927966207192393954533724783456343756999717036228608 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P03AtanPositive.lo)) = N3.frac (-334434578438) 1099511627776 := root129_rup_cert (-334434578438 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P03AtanValue.lo = N3.frac (-41804322305) (137438953472) := by simp only [q11EdgeS005G021082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P03AtanValue.hi = N3.frac (-167217289219) (549755813888) := by simp only [q11EdgeS005G021082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-334434578440 : Int) * 137438953472 = (-41804322305 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P03AtanPositive.hi)) = q11EdgeS005G021082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-334434578438 : Int) * 549755813888 = (-167217289219 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P03AtanPositive.lo)) = q11EdgeS005G021082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P03 : EV := ⟨⟨((26934498713 : Rat) / 1099511627776), ((6733624679 : Rat) / 274877906944)⟩, ⟨((-121876472201 : Rat) / 2199023255552), ((-121876472199 : Rat) / 2199023255552)⟩, ⟨((-41804322305 : Rat) / 137438953472), ((-167217289219 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G021082P03AtU_exact : edge q11EdgeS005G021082P03U q11EdgeS005G021082Y = q11EdgeS005G021082P03 := by
  refine q11Edge082_exact q11EdgeS005G021082P03U q11EdgeS005G021082Y q11EdgeS005G021082P03LogArgument q11EdgeS005G021082P03AtanArgument q11EdgeS005G021082P03LogValue q11EdgeS005G021082P03AtanValue q11EdgeS005G021082P03
    q11EdgeS005G021082P03LogArgument_exact q11EdgeS005G021082P03AtanArgument_exact q11EdgeS005G021082P03LogValue_exact q11EdgeS005G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P03U = N3.frac (-1841046037589256572241) (6497414909170867611250) := by simp only [q11EdgeS005G021082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (6497414909170867611250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1841046037589256572241 : Int) * 1 < (0 : Int) * 6497414909170867611250 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P03LogValue.lo = N3.frac (-121876472201) (1099511627776) := by simp only [q11EdgeS005G021082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P03LogValue.hi = N3.frac (-121876472199) (1099511627776) := by simp only [q11EdgeS005G021082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-121876472201 : Int) * (2199023255552 : Int) = (-121876472201 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) = N3.frac (-121876472201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-121876472199 : Int) * (2199023255552 : Int) = (-121876472199 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) = N3.frac (-121876472199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P03AtanValue.lo = N3.frac (-41804322305) (137438953472) := by simp only [q11EdgeS005G021082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P03AtanValue.hi = N3.frac (-167217289219) (549755813888) := by simp only [q11EdgeS005G021082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-121876472199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2320899727751 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2320899727751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1841046037589256572241 : Int) * (-2320899727751 : Int) * (14287966486237023675527368540160000 : Int) = (4272883247417962890876624363959991 : Int) * 6497414909170867611250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (4272883247417962890876624363959991) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-41804322305 : Int) * (5581236908686337373252878336 : Int) = (-1532372664215364875498828125 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.lo) = N3.frac (-1532372664215364875498828125) (5581236908686337373252878336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4272883247417962890876624363959991 : Int) * 5581236908686337373252878336 + (-1532372664215364875498828125 : Int) * 14287966486237023675527368540160000) * (14287966486237023675527368540160000 : Int) = (350009227026628809599624363959991 : Int) * 14287966486237023675527368540160000 * 5581236908686337373252878336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.lo)) = N3.frac (350009227026628809599624363959991) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-121876472201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2320899727753 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2320899727753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6497414909170867611250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (348486987469195699403106549760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1841046037589256572241 : Int) * (-2320899727753 : Int) * (348486987469195699403106549760000 : Int) = (104216664571259633730531777490353 : Int) * 6497414909170867611250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (104216664571259633730531777490353) (348486987469195699403106549760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-167217289219 : Int) * (22324947634745349493011513344 : Int) = (-6129490656824803659256484375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.hi) = N3.frac (-6129490656824803659256484375) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (348486987469195699403106549760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((104216664571259633730531777490353 : Int) * 22324947634745349493011513344 + (-6129490656824803659256484375 : Int) * 348486987469195699403106549760000) * (14287966486237023675527368540160000 : Int) = (350009227053770641027652877104473 : Int) * 348486987469195699403106549760000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.hi)) = N3.frac (350009227053770641027652877104473) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14287966486237023675527368540160000 : Nat) := by decide +kernel
  have hInt79 : (26934498713 : Int) * 14287966486237023675527368540160000 ≤ (350009227026628809599624363959991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (350009227026628809599624363959991 : Int) * 1099511627776 < ((26934498713 : Int)+1) * 14287966486237023675527368540160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.lo))) = N3.frac (26934498713) 1099511627776 := root129_rdn_cert (26934498713 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14287966486237023675527368540160000 : Nat) := by decide +kernel
  have hInt83 : ((26934498716 : Int)-1) * 14287966486237023675527368540160000 < (350009227053770641027652877104473 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (350009227053770641027652877104473 : Int) * 1099511627776 ≤ (26934498716 : Int) * 14287966486237023675527368540160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.hi))) = N3.frac (26934498716) 1099511627776 := root129_rup_cert (26934498716 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P03.g.lo = N3.frac (26934498713) (1099511627776) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (26934498713 : Int) * 1099511627776 = (26934498713 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.lo))) = q11EdgeS005G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P03.g.hi = N3.frac (6733624679) (274877906944) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (26934498716 : Int) * 274877906944 = (6733624679 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P03AtanValue.hi))) = q11EdgeS005G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P03.l.lo = N3.frac (-121876472201) (2199023255552) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-121876472201 : Int) * 2199023255552 = (-121876472201 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.lo) = q11EdgeS005G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P03.l.hi = N3.frac (-121876472199) (2199023255552) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-121876472199 : Int) * 2199023255552 = (-121876472199 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P03LogValue.hi) = q11EdgeS005G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P03.a.lo = N3.frac (-41804322305) (137438953472) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-41804322305 : Int) * 137438953472 = (-41804322305 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P03AtanValue.lo = q11EdgeS005G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P03.a.hi = N3.frac (-167217289219) (549755813888) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-167217289219 : Int) * 549755813888 = (-167217289219 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P03AtanValue.hi = q11EdgeS005G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P03_exact : edge (q11EdgeS005G021082X - pinnedEdge 3) q11EdgeS005G021082Y = q11EdgeS005G021082P03 := by
  rw [q11EdgeS005G021082P03U_exact]
  exact q11EdgeS005G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
