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

def q11EdgeS005G021082P01U : Rat := ((-433384620593079338857 : Rat) / 12994829818341735222500)
def q11EdgeS005G021082P01LogArgument : Rat := ((137777664855281341528933152460859056230066449 : Rat) / 168865602007663495242524511972297124506250000)
def q11EdgeS005G021082P01AtanArgument : Rat := ((-433384620593079338857 : Rat) / 11729869676425000000000)
theorem q11EdgeS005G021082P01U_exact : q11EdgeS005G021082X - pinnedEdge 1 = q11EdgeS005G021082P01U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (12 : Int) * 25989659636683470445000) * (12994829818341735222500 : Int) = (-433384620593079338857 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 1) = N3.frac (-433384620593079338857) (12994829818341735222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P01U = N3.frac (-433384620593079338857) (12994829818341735222500) := by simp only [q11EdgeS005G021082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-433384620593079338857 : Int) * 12994829818341735222500 = (-433384620593079338857 : Int) * 12994829818341735222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 1) = q11EdgeS005G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P01LogArgument_exact : q11EdgeS005G021082P01U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P01LogArgument := by
  have hBridge1 : q11EdgeS005G021082P01U = N3.frac (-433384620593079338857) (12994829818341735222500) := by simp only [q11EdgeS005G021082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-433384620593079338857 : Int) * (-433384620593079338857 : Int) * (168865602007663495242524511972297124506250000 : Int) = (187822229366607328152527460859056230066449 : Int) * 12994829818341735222500 * 12994829818341735222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01U * q11EdgeS005G021082P01U) = N3.frac (187822229366607328152527460859056230066449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01U ^ 2) = (q11EdgeS005G021082P01U * q11EdgeS005G021082P01U) := pow_two q11EdgeS005G021082P01U
  have hBridge8 : (q11EdgeS005G021082P01U ^ 2) = N3.frac (187822229366607328152527460859056230066449) (168865602007663495242524511972297124506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((187822229366607328152527460859056230066449 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 168865602007663495242524511972297124506250000) * (168865602007663495242524511972297124506250000 : Int) = (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P01U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P01LogArgument = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 = (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P01U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P01AtanArgument_exact : q11EdgeS005G021082P01U / q11EdgeS005G021082Y = q11EdgeS005G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P01U = N3.frac (-433384620593079338857) (12994829818341735222500) := by simp only [q11EdgeS005G021082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-433384620593079338857 : Int) * 5197931927336694089 * (11729869676425000000000 : Int) = (-433384620593079338857 : Int) * 12994829818341735222500 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01U / q11EdgeS005G021082Y) = N3.frac (-433384620593079338857) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P01AtanArgument = N3.frac (-433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-433384620593079338857 : Int) * 11729869676425000000000 = (-433384620593079338857 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P01U / q11EdgeS005G021082Y) = q11EdgeS005G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P01LogK : Int := 0
def q11EdgeS005G021082P01LogDown : Rat := ((112136621339 : Rat) / 137438953472)
def q11EdgeS005G021082P01LogUp : Rat := ((897092970713 : Rat) / 1099511627776)
def q11EdgeS005G021082P01LogY : Rat := ((-25302332133 : Rat) / 249575574811)
theorem q11EdgeS005G021082P01LogK_exact : logRed q11EdgeS005G021082P01LogArgument = q11EdgeS005G021082P01LogK := by
  have hBridge1 : q11EdgeS005G021082P01LogArgument = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168865602007663495242524511972297124506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (38292997225559282375477337656164326930706049 : Int) * 137777664855281341528933152460859056230066449 + (-31243306365069495490030295394687108920283081 : Int) * 168865602007663495242524511972297124506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P01LogArgument.num = (137777664855281341528933152460859056230066449 : Int) ∧ q11EdgeS005G021082P01LogArgument.den = (168865602007663495242524511972297124506250000 : Nat) := N3.canonical hInt2 (38292997225559282375477337656164326930706049) (-31243306365069495490030295394687108920283081) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 137777664855281341528933152460859056230066449 := by decide +kernel
  have hInt6 : (137777664855281341528933152460859056230066449 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 137777664855281341528933152460859056230066449 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 168865602007663495242524511972297124506250000 := by decide +kernel
  have hInt9 : (168865602007663495242524511972297124506250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 168865602007663495242524511972297124506250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (137777664855281341528933152460859056230066449 : Int) * 1 * (168865602007663495242524511972297124506250000 : Int) = (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P01LogArgument / pow2z (0 : Int)) = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (168865602007663495242524511972297124506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (137777664855281341528933152460859056230066449 : Int) * 3 ≤ (4 : Int) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (168865602007663495242524511972297124506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 168865602007663495242524511972297124506250000 ≤ (137777664855281341528933152460859056230066449 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 137777664855281341528933152460859056230066449 : Int) - (Nat.log2 168865602007663495242524511972297124506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082P01LogDown_exact : rdn (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK) = q11EdgeS005G021082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogArgument = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137777664855281341528933152460859056230066449 : Int) * 1 * (168865602007663495242524511972297124506250000 : Int) = (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK) = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168865602007663495242524511972297124506250000 : Nat) := by decide +kernel
  have hInt17 : (897092970712 : Int) * 168865602007663495242524511972297124506250000 ≤ (137777664855281341528933152460859056230066449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (137777664855281341528933152460859056230066449 : Int) * 1099511627776 < ((897092970712 : Int)+1) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK)) = N3.frac (897092970712) 1099511627776 := root129_rdn_cert (897092970712 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P01LogDown = N3.frac (112136621339) (137438953472) := by simp only [q11EdgeS005G021082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (897092970712 : Int) * 137438953472 = (112136621339 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK)) = q11EdgeS005G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P01LogUp_exact : rup (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK) = q11EdgeS005G021082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogArgument = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137777664855281341528933152460859056230066449 : Int) * 1 * (168865602007663495242524511972297124506250000 : Int) = (137777664855281341528933152460859056230066449 : Int) * 168865602007663495242524511972297124506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK) = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168865602007663495242524511972297124506250000 : Nat) := by decide +kernel
  have hInt17 : ((897092970713 : Int)-1) * 168865602007663495242524511972297124506250000 < (137777664855281341528933152460859056230066449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (137777664855281341528933152460859056230066449 : Int) * 1099511627776 ≤ (897092970713 : Int) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK)) = N3.frac (897092970713) 1099511627776 := root129_rup_cert (897092970713 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P01LogUp = N3.frac (897092970713) (1099511627776) := by simp only [q11EdgeS005G021082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (897092970713 : Int) * 1099511627776 = (897092970713 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P01LogArgument / pow2z q11EdgeS005G021082P01LogK)) = q11EdgeS005G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P01LogY_exact : logCoordinate q11EdgeS005G021082P01LogDown = q11EdgeS005G021082P01LogY := by
  have hBridge1 : q11EdgeS005G021082P01LogDown = N3.frac (112136621339) (137438953472) := by simp only [q11EdgeS005G021082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((112136621339 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-25302332133 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P01LogDown - (1 : Rat)) = N3.frac (-25302332133) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((112136621339 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (249575574811 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P01LogDown + (1 : Rat)) = N3.frac (249575574811) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25302332133 : Int) * 137438953472 * (249575574811 : Int) = (-25302332133 : Int) * 137438953472 * (249575574811 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P01LogDown - (1 : Rat)) / (q11EdgeS005G021082P01LogDown + (1 : Rat))) = N3.frac (-25302332133) (249575574811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P01LogDown = ((q11EdgeS005G021082P01LogDown - (1 : Rat)) / (q11EdgeS005G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P01LogDown = N3.frac (-25302332133) (249575574811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25302332133 : Int) * 249575574811 = (-25302332133 : Int) * 249575574811 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P01LogDown = q11EdgeS005G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P01LogH0 : Rat := ((362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652 : Rat) / 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385)
def q11EdgeS005G021082P01LogH1 : Rat := ((5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409 : Rat) / 17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555)
def q11EdgeS005G021082P01LogH2 : Rat := ((18745864622055520510107479635869780286999174494989947072261148265234272 : Rat) / 93040751528232873152249422565392555724440730790699518638557256613238985)
def q11EdgeS005G021082P01LogH3 : Rat := ((43021741047738084366023157897510737103892339655 : Rat) / 298743899341832214144639124247842505659361317757)
def q11EdgeS005G021082P01LogH4 : Rat := ((690929515066969433510132 : Rat) / 6166508786681864710886379)
def q11EdgeS005G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P01LogP1 : Rat := ((640208011368644329689 : Rat) / 62287967542241057685721)
def q11EdgeS005G021082P01LogP2 : Rat := ((409866297820594227289144518969852126836721 : Rat) / 3879790900543275508371936678543409164407289841)
def q11EdgeS005G021082P01LogP3 : Rat := ((262399687454751151713050134879910391868146355269105020995709769 : Rat) / 241664289683721748447401097572448196686859041014803944515733134060361)
def q11EdgeS005G021082P01LogP4 : Rat := ((167990382089160044230530910436307266882592157286351224850904264420667158137794031841 : Rat) / 15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281)
def q11EdgeS005G021082P01LogP5 : Rat := ((107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449 : Rat) / 937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601)
def q11EdgeS005G021082P01LogP6 : Rat := ((68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361 : Rat) / 58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321)
theorem q11EdgeS005G021082P01LogH6_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 6 0 = q11EdgeS005G021082P01LogH6 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P01LogH5_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 5 1 = q11EdgeS005G021082P01LogH5 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62287967542241057685721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH6)) = q11EdgeS005G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 5 0 q11EdgeS005G021082P01LogH6 q11EdgeS005G021082P01LogH5 q11EdgeS005G021082P01LogH6_exact hBridge32
theorem q11EdgeS005G021082P01LogH4_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 4 2 = q11EdgeS005G021082P01LogH4 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH4 = N3.frac (690929515066969433510132) (6166508786681864710886379) := by simp only [q11EdgeS005G021082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (685167642964651634542931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (1 : Int) * (685167642964651634542931 : Int) = (640208011368644329689 : Int) * 62287967542241057685721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH5) = N3.frac (640208011368644329689) (685167642964651634542931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (685167642964651634542931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6166508786681864710886379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 685167642964651634542931 + (640208011368644329689 : Int) * 9) * (6166508786681864710886379 : Int) = (690929515066969433510132 : Int) * 9 * 685167642964651634542931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH5)) = N3.frac (690929515066969433510132) (6166508786681864710886379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6166508786681864710886379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6166508786681864710886379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (690929515066969433510132 : Int) * 6166508786681864710886379 = (690929515066969433510132 : Int) * 6166508786681864710886379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH5)) = q11EdgeS005G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 4 1 q11EdgeS005G021082P01LogH5 q11EdgeS005G021082P01LogH4 q11EdgeS005G021082P01LogH5_exact hBridge32
theorem q11EdgeS005G021082P01LogH3_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 3 3 = q11EdgeS005G021082P01LogH3 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH3 = N3.frac (43021741047738084366023157897510737103892339655) (298743899341832214144639124247842505659361317757) := by simp only [q11EdgeS005G021082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH4 = N3.frac (690929515066969433510132) (6166508786681864710886379) := by simp only [q11EdgeS005G021082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6166508786681864710886379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42677699905976030592091303463977500808480188251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (690929515066969433510132 : Int) * (42677699905976030592091303463977500808480188251 : Int) = (49148734537436253418836347647605185058878772 : Int) * 62287967542241057685721 * 6166508786681864710886379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH4) = N3.frac (49148734537436253418836347647605185058878772) (42677699905976030592091303463977500808480188251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42677699905976030592091303463977500808480188251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (298743899341832214144639124247842505659361317757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42677699905976030592091303463977500808480188251 + (49148734537436253418836347647605185058878772 : Int) * 7) * (298743899341832214144639124247842505659361317757 : Int) = (43021741047738084366023157897510737103892339655 : Int) * 7 * 42677699905976030592091303463977500808480188251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH4)) = N3.frac (43021741047738084366023157897510737103892339655) (298743899341832214144639124247842505659361317757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298743899341832214144639124247842505659361317757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (298743899341832214144639124247842505659361317757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43021741047738084366023157897510737103892339655 : Int) * 298743899341832214144639124247842505659361317757 = (43021741047738084366023157897510737103892339655 : Int) * 298743899341832214144639124247842505659361317757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH4)) = q11EdgeS005G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 3 2 q11EdgeS005G021082P01LogH4 q11EdgeS005G021082P01LogH3 q11EdgeS005G021082P01LogH4_exact hBridge32
theorem q11EdgeS005G021082P01LogH2_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 2 4 = q11EdgeS005G021082P01LogH2 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH2 = N3.frac (18745864622055520510107479635869780286999174494989947072261148265234272) (93040751528232873152249422565392555724440730790699518638557256613238985) := by simp only [q11EdgeS005G021082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH3 = N3.frac (43021741047738084366023157897510737103892339655) (298743899341832214144639124247842505659361317757) := by simp only [q11EdgeS005G021082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (298743899341832214144639124247842505659361317757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18608150305646574630449884513078511144888146158139903727711451322647797 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (43021741047738084366023157897510737103892339655 : Int) * (18608150305646574630449884513078511144888146158139903727711451322647797 : Int) = (27542863281789175931519024558253828422205667370008668909939388517295 : Int) * 62287967542241057685721 * 298743899341832214144639124247842505659361317757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH3) = N3.frac (27542863281789175931519024558253828422205667370008668909939388517295) (18608150305646574630449884513078511144888146158139903727711451322647797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18608150305646574630449884513078511144888146158139903727711451322647797 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93040751528232873152249422565392555724440730790699518638557256613238985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18608150305646574630449884513078511144888146158139903727711451322647797 + (27542863281789175931519024558253828422205667370008668909939388517295 : Int) * 5) * (93040751528232873152249422565392555724440730790699518638557256613238985 : Int) = (18745864622055520510107479635869780286999174494989947072261148265234272 : Int) * 5 * 18608150305646574630449884513078511144888146158139903727711451322647797 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH3)) = N3.frac (18745864622055520510107479635869780286999174494989947072261148265234272) (93040751528232873152249422565392555724440730790699518638557256613238985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93040751528232873152249422565392555724440730790699518638557256613238985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93040751528232873152249422565392555724440730790699518638557256613238985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18745864622055520510107479635869780286999174494989947072261148265234272 : Int) * 93040751528232873152249422565392555724440730790699518638557256613238985 = (18745864622055520510107479635869780286999174494989947072261148265234272 : Int) * 93040751528232873152249422565392555724440730790699518638557256613238985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH3)) = q11EdgeS005G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 2 3 q11EdgeS005G021082P01LogH3 q11EdgeS005G021082P01LogH2 q11EdgeS005G021082P01LogH3_exact hBridge32
theorem q11EdgeS005G021082P01LogH1_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 1 5 = q11EdgeS005G021082P01LogH1 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH1 = N3.frac (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409) (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555) := by simp only [q11EdgeS005G021082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH2 = N3.frac (18745864622055520510107479635869780286999174494989947072261148265234272) (93040751528232873152249422565392555724440730790699518638557256613238985) := by simp only [q11EdgeS005G021082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93040751528232873152249422565392555724440730790699518638557256613238985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (18745864622055520510107479635869780286999174494989947072261148265234272 : Int) * (5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185 : Int) = (12001252711071988215384011617693759472257183616471960203129497130709032773947725383989901408 : Int) * 62287967542241057685721 * 93040751528232873152249422565392555724440730790699518638557256613238985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH2) = N3.frac (12001252711071988215384011617693759472257183616471960203129497130709032773947725383989901408) (5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185 + (12001252711071988215384011617693759472257183616471960203129497130709032773947725383989901408 : Int) * 3) * (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 : Int) = (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409 : Int) * 3 * 5795319311296284287765853667436249683341362659862666825594914442027714062126562982093995033185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH2)) = N3.frac (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409) (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409 : Int) * 17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 = (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409 : Int) * 17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH2)) = q11EdgeS005G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 1 4 q11EdgeS005G021082P01LogH2 q11EdgeS005G021082P01LogH1 q11EdgeS005G021082P01LogH2_exact hBridge32
theorem q11EdgeS005G021082P01LogH0_exact : hsum (q11EdgeS005G021082P01LogY ^ 2) 0 6 = q11EdgeS005G021082P01LogH0 := by
  have hBridge1 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge8 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P01LogH0 = N3.frac (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652) (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385) := by simp only [q11EdgeS005G021082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P01LogH1 = N3.frac (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409) (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555) := by simp only [q11EdgeS005G021082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (640208011368644329689 : Int) * (5831323069429500252412005702289330961758134210712082706204302933419841160448406158245964737409 : Int) * (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) = (1244419915309186481816842750458663623041462757081546147352602984415998771214886571899051640062585504703423902545267 : Int) * 62287967542241057685721 * 17385957933888852863297561002308749050024087979588000476784743326083142186379688946281985099555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH1) = N3.frac (1244419915309186481816842750458663623041462757081546147352602984415998771214886571899051640062585504703423902545267) (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 + (1244419915309186481816842750458663623041462757081546147352602984415998771214886571899051640062585504703423902545267 : Int) * 1) * (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) = (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652 : Int) * 1 * 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH1)) = N3.frac (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652) (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652 : Int) * 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 = (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652 : Int) * 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P01LogY ^ 2) * q11EdgeS005G021082P01LogH1)) = q11EdgeS005G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 0 5 q11EdgeS005G021082P01LogH1 q11EdgeS005G021082P01LogH0 q11EdgeS005G021082P01LogH1_exact hBridge32
theorem q11EdgeS005G021082P01LogP0_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P01LogP0 := by
  have hBridge1 : q11EdgeS005G021082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P01LogP1_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P01LogP1 := by
  have hBridge1 : q11EdgeS005G021082P01LogP1 = N3.frac (640208011368644329689) (62287967542241057685721) := by simp only [q11EdgeS005G021082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (640208011368644329689 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 1 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP0 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (640208011368644329689 : Int) * 62287967542241057685721 = (640208011368644329689 : Int) * 62287967542241057685721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP0 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 0 q11EdgeS005G021082P01LogP0 q11EdgeS005G021082P01LogP1 q11EdgeS005G021082P01LogP0_exact hBridge19
theorem q11EdgeS005G021082P01LogP2_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P01LogP2 := by
  have hBridge1 : q11EdgeS005G021082P01LogP2 = N3.frac (409866297820594227289144518969852126836721) (3879790900543275508371936678543409164407289841) := by simp only [q11EdgeS005G021082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP1 = N3.frac (640208011368644329689) (62287967542241057685721) := by simp only [q11EdgeS005G021082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3879790900543275508371936678543409164407289841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (640208011368644329689 : Int) * (640208011368644329689 : Int) * (3879790900543275508371936678543409164407289841 : Int) = (409866297820594227289144518969852126836721 : Int) * 62287967542241057685721 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP1 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (409866297820594227289144518969852126836721) (3879790900543275508371936678543409164407289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3879790900543275508371936678543409164407289841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3879790900543275508371936678543409164407289841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (409866297820594227289144518969852126836721 : Int) * 3879790900543275508371936678543409164407289841 = (409866297820594227289144518969852126836721 : Int) * 3879790900543275508371936678543409164407289841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP1 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 1 q11EdgeS005G021082P01LogP1 q11EdgeS005G021082P01LogP2 q11EdgeS005G021082P01LogP1_exact hBridge19
theorem q11EdgeS005G021082P01LogP3_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P01LogP3 := by
  have hBridge1 : q11EdgeS005G021082P01LogP3 = N3.frac (262399687454751151713050134879910391868146355269105020995709769) (241664289683721748447401097572448196686859041014803944515733134060361) := by simp only [q11EdgeS005G021082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP2 = N3.frac (409866297820594227289144518969852126836721) (3879790900543275508371936678543409164407289841) := by simp only [q11EdgeS005G021082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (3879790900543275508371936678543409164407289841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (241664289683721748447401097572448196686859041014803944515733134060361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (409866297820594227289144518969852126836721 : Int) * (640208011368644329689 : Int) * (241664289683721748447401097572448196686859041014803944515733134060361 : Int) = (262399687454751151713050134879910391868146355269105020995709769 : Int) * 3879790900543275508371936678543409164407289841 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP2 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (262399687454751151713050134879910391868146355269105020995709769) (241664289683721748447401097572448196686859041014803944515733134060361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241664289683721748447401097572448196686859041014803944515733134060361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (241664289683721748447401097572448196686859041014803944515733134060361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262399687454751151713050134879910391868146355269105020995709769 : Int) * 241664289683721748447401097572448196686859041014803944515733134060361 = (262399687454751151713050134879910391868146355269105020995709769 : Int) * 241664289683721748447401097572448196686859041014803944515733134060361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP2 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 2 q11EdgeS005G021082P01LogP2 q11EdgeS005G021082P01LogP3 q11EdgeS005G021082P01LogP2_exact hBridge19
theorem q11EdgeS005G021082P01LogP4_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P01LogP4 := by
  have hBridge1 : q11EdgeS005G021082P01LogP4 = N3.frac (167990382089160044230530910436307266882592157286351224850904264420667158137794031841) (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281) := by simp only [q11EdgeS005G021082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP3 = N3.frac (262399687454751151713050134879910391868146355269105020995709769) (241664289683721748447401097572448196686859041014803944515733134060361) := by simp only [q11EdgeS005G021082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (241664289683721748447401097572448196686859041014803944515733134060361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (262399687454751151713050134879910391868146355269105020995709769 : Int) * (640208011368644329689 : Int) * (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 : Int) = (167990382089160044230530910436307266882592157286351224850904264420667158137794031841 : Int) * 241664289683721748447401097572448196686859041014803944515733134060361 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP3 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (167990382089160044230530910436307266882592157286351224850904264420667158137794031841) (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167990382089160044230530910436307266882592157286351224850904264420667158137794031841 : Int) * 15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 = (167990382089160044230530910436307266882592157286351224850904264420667158137794031841 : Int) * 15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP3 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 3 q11EdgeS005G021082P01LogP3 q11EdgeS005G021082P01LogP4 q11EdgeS005G021082P01LogP3_exact hBridge19
theorem q11EdgeS005G021082P01LogP5_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P01LogP5 := by
  have hBridge1 : q11EdgeS005G021082P01LogP5 = N3.frac (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449) (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601) := by simp only [q11EdgeS005G021082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP4 = N3.frac (167990382089160044230530910436307266882592157286351224850904264420667158137794031841) (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281) := by simp only [q11EdgeS005G021082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167990382089160044230530910436307266882592157286351224850904264420667158137794031841 : Int) * (640208011368644329689 : Int) * (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 : Int) = (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449 : Int) * 15052777431938400747443775759574674502185357558084848897649128420851205356172890862581805281 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP4 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449) (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449 : Int) * 937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 = (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449 : Int) * 937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP4 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 4 q11EdgeS005G021082P01LogP4 q11EdgeS005G021082P01LogP5 q11EdgeS005G021082P01LogP4_exact hBridge19
theorem q11EdgeS005G021082P01LogP6_exact : (q11EdgeS005G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P01LogP6 := by
  have hBridge1 : q11EdgeS005G021082P01LogP6 = N3.frac (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361) (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321) := by simp only [q11EdgeS005G021082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P01LogP5 = N3.frac (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449) (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601) := by simp only [q11EdgeS005G021082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge10 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge9.trans hBridge8
  have hInt11 : (937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107548788446359878376957615582853076782137882468866889594806595189959110127288037482480920616170167627449 : Int) * (640208011368644329689 : Int) * (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 : Int) = (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361 : Int) * 937606912101157807591582812457522374308505709588432117868668220690790872131476694272856226255584466718080116092601 * 62287967542241057685721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P01LogP5 * (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361) (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361 : Int) * 58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 = (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361 : Int) * 58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P01LogP5 * (q11EdgeS005G021082P01LogY ^ 2)) = q11EdgeS005G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01LogY ^ 2) 5 q11EdgeS005G021082P01LogP5 q11EdgeS005G021082P01LogP6 q11EdgeS005G021082P01LogP5_exact hBridge19
def q11EdgeS005G021082P01LogPositive : QI := ⟨((-111854352801 : Rat) / 549755813888), ((-223708705599 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P01LogPositive_exact : logPos q11EdgeS005G021082P01LogArgument q11EdgeS005G021082P01LogK = q11EdgeS005G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P01LogArgument q11EdgeS005G021082P01LogK q11EdgeS005G021082P01LogDown q11EdgeS005G021082P01LogUp q11EdgeS005G021082P01LogY q11EdgeS005G021082P01LogH0 q11EdgeS005G021082P01LogP6 q11EdgeS005G021082P01LogPositive
    q11EdgeS005G021082P01LogDown_exact q11EdgeS005G021082P01LogUp_exact q11EdgeS005G021082P01LogY_exact q11EdgeS005G021082P01LogH0_exact q11EdgeS005G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01LogDown = N3.frac (112136621339) (137438953472) := by simp only [q11EdgeS005G021082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P01LogUp = N3.frac (897092970713) (1099511627776) := by simp only [q11EdgeS005G021082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P01LogY = N3.frac (-25302332133) (249575574811) := by simp only [q11EdgeS005G021082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P01LogH0 = N3.frac (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652) (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385) := by simp only [q11EdgeS005G021082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P01LogP6 = N3.frac (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361) (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321) := by simp only [q11EdgeS005G021082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (112136621339 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (249575574811 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25302332133 : Int) * 1 < (0 : Int) * 249575574811 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P01LogY) = N3.frac (25302332133) (249575574811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25302332133) (249575574811))
  have hInt18 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25302332133 : Int) * (362223081074254942404576225546604777731816160948627911526789867950370484541833413866948698748462605191164268598196652 : Int) * (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) = (-9165088703579384988237373317895713556655054905619167768084976366179485960277611370418783847005762259677288281033594013752618716 : Int) * 249575574811 * 360978661158945755922759382796146114108774698191546365379437264965954485770618527295049647108400019686460844695651385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0) = N3.frac (-9165088703579384988237373317895713556655054905619167768084976366179485960277611370418783847005762259677288281033594013752618716) (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9165088703579384988237373317895713556655054905619167768084976366179485960277611370418783847005762259677288281033594013752618716 : Int) * (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) = (-18330177407158769976474746635791427113310109811238335536169952732358971920555222740837567694011524519354576562067188027505237432 : Int) * 1 * 90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) = N3.frac (-18330177407158769976474746635791427113310109811238335536169952732358971920555222740837567694011524519354576562067188027505237432) (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14575620104697116346302426260237968960272676860736638542800274058989875124993325799370271301930339741226397828922463682029044422857839813139525464331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25302332133 : Int) * (68853595976351088951586348399938079451627387595667509582357025162289735165319879076945587578284683515585385593318704082033361 : Int) * (14575620104697116346302426260237968960272676860736638542800274058989875124993325799370271301930339741226397828922463682029044422857839813139525464331 : Int) = (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 249575574811 * 58401628908337781892231509585301864062197309045534323430513026714881202513931393624970330919000115635984890284730819295290291406391450321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) = N3.frac (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013) (14575620104697116346302426260237968960272676860736638542800274058989875124993325799370271301930339741226397828922463682029044422857839813139525464331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (249575574811 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25302332133 : Int) * (-25302332133 : Int) * (62287967542241057685721 : Int) = (640208011368644329689 : Int) * 249575574811 * 249575574811 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) = N3.frac (640208011368644329689) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P01LogY ^ 2) = (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogY) := pow_two q11EdgeS005G021082P01LogY
  have hBridge39 : (q11EdgeS005G021082P01LogY ^ 2) = N3.frac (640208011368644329689) (62287967542241057685721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 62287967542241057685721 - (640208011368644329689 : Int) * 1) * (62287967542241057685721 : Int) = (61647759530872413356032 : Int) * 1 * 62287967542241057685721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2)) = N3.frac (61647759530872413356032) (62287967542241057685721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14575620104697116346302426260237968960272676860736638542800274058989875124993325799370271301930339741226397828922463682029044422857839813139525464331 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (62287967542241057685721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (14425809007467706940436505144998036531413494095708809574266435386533633886003285439474346134577703096939874512736034837551694938774602130849007665152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (61647759530872413356032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 62287967542241057685721 * (14425809007467706940436505144998036531413494095708809574266435386533633886003285439474346134577703096939874512736034837551694938774602130849007665152 : Int) = (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 14575620104697116346302426260237968960272676860736638542800274058989875124993325799370271301930339741226397828922463682029044422857839813139525464331 * (61647759530872413356032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))) = N3.frac (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013) (14425809007467706940436505144998036531413494095708809574266435386533633886003285439474346134577703096939874512736034837551694938774602130849007665152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14425809007467706940436505144998036531413494095708809574266435386533633886003285439474346134577703096939874512736034837551694938774602130849007665152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * (7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 : Int) = (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 1 * 14425809007467706940436505144998036531413494095708809574266435386533633886003285439474346134577703096939874512736034837551694938774602130849007665152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2)))) = N3.frac (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013) (7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082P01LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((897092970713 : Int) * 137438953472 - (112136621339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (897092970712 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (112136621339 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (897092970712 : Int) = (1 : Int) * 1099511627776 * (112136621339 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) / q11EdgeS005G021082P01LogDown) = N3.frac (1) (897092970712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-18330177407158769976474746635791427113310109811238335536169952732358971920555222740837567694011524519354576562067188027505237432 : Int) * 7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 - (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235) * (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) = (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917 : Int) * 90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 * 7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) = N3.frac (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917) (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917 : Int) * 1 + (0 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) * (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) = (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogK : Rat) * L2.lo)) = N3.frac (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917) (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-18330177407158769976474746635791427113310109811238335536169952732358971920555222740837567694011524519354576562067188027505237432 : Int) * 7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 + (1742156553945027666069264544443886402919218668304703639289757567642093105929533243592274720074598200738131508203023116404750978008289013 : Int) * 90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235) * (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) = (-565007184476706391541101296517555255809334809983582196556720563894301475928041161449266488874536210446964451731769273919356449739202041609720863424907 : Int) * 90091456853249086469191580678591750864241442280048226320530885523591803131466039244668308671861638939772181309161794763443263235 * 7212904503733853470218252572499018265706747047854404787133217693266816943001642719737173067288851548469937256368017418775847469387301065424503832576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) = N3.frac (-565007184476706391541101296517555255809334809983582196556720563894301475928041161449266488874536210446964451731769273919356449739202041609720863424907) (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (897092970712 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-565007184476706391541101296517555255809334809983582196556720563894301475928041161449266488874536210446964451731769273919356449739202041609720863424907 : Int) * 897092970712 + (1 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) * (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) = (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 * 897092970712 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) / q11EdgeS005G021082P01LogDown)) = N3.frac (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427) (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427 : Int) * 1 + (0 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) * (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Int) = (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) / q11EdgeS005G021082P01LogDown)) + ((q11EdgeS005G021082P01LogK : Rat) * L2.hi)) = N3.frac (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427) (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Nat) := by decide +kernel
  have hInt114 : (-223708705602 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 ≤ (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-565007184478047852087638967820428589508556602513829994931315185696554589255125573140832229472102261981421892346337635180672777538833699862787245964917 : Int) * 1099511627776 < ((-223708705602 : Int)+1) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogK : Rat) * L2.lo))) = N3.frac (-223708705602) 1099511627776 := root129_rdn_cert (-223708705602 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 : Nat) := by decide +kernel
  have hInt118 : ((-223708705599 : Int)-1) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 < (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-565007184473610872654431697335738824204750033525203822713195133451505583394587188402039952657812187022058220254303020860048990749748818634154110124427 : Int) * 1099511627776 ≤ (-223708705599 : Int) * 2776968233937533586034027240412122032297097613423945843046288811907724523055632447098811630906207846160925843701686706228701275714110910188433975541760 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) / q11EdgeS005G021082P01LogDown)) + ((q11EdgeS005G021082P01LogK : Rat) * L2.hi))) = N3.frac (-223708705599) 1099511627776 := root129_rup_cert (-223708705599 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P01LogPositive.lo = N3.frac (-111854352801) (549755813888) := by simp only [q11EdgeS005G021082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P01LogPositive.hi = N3.frac (-223708705599) (1099511627776) := by simp only [q11EdgeS005G021082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-223708705602 : Int) * 549755813888 = (-111854352801 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogK : Rat) * L2.lo))) = q11EdgeS005G021082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-223708705599 : Int) * 1099511627776 = (-223708705599 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P01LogY * q11EdgeS005G021082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P01LogY) * q11EdgeS005G021082P01LogP6) / ((1 : Rat) - (q11EdgeS005G021082P01LogY ^ 2))))) + ((q11EdgeS005G021082P01LogUp - q11EdgeS005G021082P01LogDown) / q11EdgeS005G021082P01LogDown)) + ((q11EdgeS005G021082P01LogK : Rat) * L2.hi))) = q11EdgeS005G021082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P01LogValue : QI := ⟨((-111854352801 : Rat) / 549755813888), ((-223708705599 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P01LogValue_exact : logI q11EdgeS005G021082P01LogArgument = q11EdgeS005G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P01LogArgument q11EdgeS005G021082P01LogK q11EdgeS005G021082P01LogPositive q11EdgeS005G021082P01LogValue q11EdgeS005G021082P01LogK_exact q11EdgeS005G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01LogArgument = N3.frac (137777664855281341528933152460859056230066449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (168865602007663495242524511972297124506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 168865602007663495242524511972297124506250000 < (137777664855281341528933152460859056230066449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P01LogPositive.lo = N3.frac (-111854352801) (549755813888) := by simp only [q11EdgeS005G021082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P01LogPositive.hi = N3.frac (-223708705599) (1099511627776) := by simp only [q11EdgeS005G021082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P01LogValue.lo = N3.frac (-111854352801) (549755813888) := by simp only [q11EdgeS005G021082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P01LogValue.hi = N3.frac (-223708705599) (1099511627776) := by simp only [q11EdgeS005G021082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-111854352801 : Int) * 549755813888 = (-111854352801 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P01LogPositive.lo = q11EdgeS005G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-223708705599 : Int) * 1099511627776 = (-223708705599 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P01LogPositive.hi = q11EdgeS005G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P01AtanMagnitude : Rat := ((433384620593079338857 : Rat) / 11729869676425000000000)
def q11EdgeS005G021082P01AtanReduced : Rat := ((433384620593079338857 : Rat) / 11729869676425000000000)
def q11EdgeS005G021082P01AtanRatio : Rat := ((433384620593079338857 : Rat) / 11729869676425000000000)
def q11EdgeS005G021082P01AtanDown : Rat := ((20311880813 : Rat) / 549755813888)
def q11EdgeS005G021082P01AtanUp : Rat := ((40623761627 : Rat) / 1099511627776)
def q11EdgeS005G021082P01AtanIndex : Nat := 0
theorem q11EdgeS005G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P01AtanArgument = q11EdgeS005G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P01AtanArgument = N3.frac (-433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-433384620593079338857 : Int) * 1 < (0 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P01AtanArgument) = N3.frac (433384620593079338857) (11729869676425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-433384620593079338857) (11729869676425000000000))
  have hBridge8 : q11EdgeS005G021082P01AtanMagnitude = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (433384620593079338857 : Int) * 11729869676425000000000 = (433384620593079338857 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P01AtanArgument) = q11EdgeS005G021082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P01AtanMagnitude = q11EdgeS005G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P01AtanMagnitude = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (433384620593079338857 : Int) * 1 ≤ (1 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P01AtanReduced = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (433384620593079338857 : Int) * 11729869676425000000000 = (433384620593079338857 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P01AtanMagnitude = q11EdgeS005G021082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P01AtanIndex_exact : atIdx q11EdgeS005G021082P01AtanReduced = q11EdgeS005G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P01AtanReduced = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (433384620593079338857 : Int) * 8 < (1 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G021082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G021082P01AtanIndex]
theorem q11EdgeS005G021082P01AtanRatio_exact : (q11EdgeS005G021082P01AtanReduced - (q11EdgeS005G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P01AtanReduced * ((q11EdgeS005G021082P01AtanIndex : Rat) / 4)) = q11EdgeS005G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P01AtanReduced = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G021082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G021082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((433384620593079338857 : Int) * 1 - (0 : Int) * 11729869676425000000000) * (11729869676425000000000 : Int) = (433384620593079338857 : Int) * 11729869676425000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P01AtanReduced - ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (433384620593079338857) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (433384620593079338857 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11729869676425000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P01AtanReduced * ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P01AtanReduced * ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (433384620593079338857 : Int) * 1 * (11729869676425000000000 : Int) = (433384620593079338857 : Int) * 11729869676425000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P01AtanReduced - ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P01AtanReduced * ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (433384620593079338857) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P01AtanRatio = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (433384620593079338857 : Int) * 11729869676425000000000 = (433384620593079338857 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P01AtanReduced - ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P01AtanReduced * ((q11EdgeS005G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P01AtanDown_exact : rdn q11EdgeS005G021082P01AtanRatio = q11EdgeS005G021082P01AtanDown := by
  have hBridge1 : q11EdgeS005G021082P01AtanRatio = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11729869676425000000000 : Nat) := by decide +kernel
  have hInt3 : (40623761626 : Int) * 11729869676425000000000 ≤ (433384620593079338857 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (433384620593079338857 : Int) * 1099511627776 < ((40623761626 : Int)+1) * 11729869676425000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P01AtanRatio) = N3.frac (40623761626) 1099511627776 := root129_rdn_cert (40623761626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40623761626 : Int) * 549755813888 = (20311880813 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P01AtanRatio) = q11EdgeS005G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P01AtanUp_exact : rup q11EdgeS005G021082P01AtanRatio = q11EdgeS005G021082P01AtanUp := by
  have hBridge1 : q11EdgeS005G021082P01AtanRatio = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11729869676425000000000 : Nat) := by decide +kernel
  have hInt3 : ((40623761627 : Int)-1) * 11729869676425000000000 < (433384620593079338857 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (433384620593079338857 : Int) * 1099511627776 ≤ (40623761627 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P01AtanRatio) = N3.frac (40623761627) 1099511627776 := root129_rup_cert (40623761627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P01AtanUp = N3.frac (40623761627) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40623761627 : Int) * 1099511627776 = (40623761627 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P01AtanRatio) = q11EdgeS005G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P01AtanH0 : Rat := ((1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G021082P01AtanH1 : Rat := ((1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G021082P01AtanH2 : Rat := ((2730429443760567447019095376590824577296265625881406911579360593866802491 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G021082P01AtanH3 : Rat := ((9033450790753565948775079257983074220262587026735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G021082P01AtanH4 : Rat := ((3320832851420776572573263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P01AtanP1 : Rat := ((412572502161517540969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G021082P01AtanP2 : Rat := ((170216069539815396015023584916672593458961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G021082P01AtanP3 : Rat := ((70226469718140507537518396220634604614472290155589214737673209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G021082P01AtanP4 : Rat := ((28973510329583270682111820908464143719731102673158556184057745871225589122391199521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G021082P01AtanP5 : Rat := ((11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G021082P01AtanP6 : Rat := ((4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G021082P01AtanH6_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 6 0 = q11EdgeS005G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P01AtanH5_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 5 1 = q11EdgeS005G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-412572502161517540969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH6)) = q11EdgeS005G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 5 0 q11EdgeS005G021082P01AtanH6 q11EdgeS005G021082P01AtanH5 q11EdgeS005G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7db13480b879aed5 : q11EdgeS005G021082P01AtanH4 = N3.frac (3320832851420776572573263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanH4_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 4 2 = q11EdgeS005G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH4 = N3.frac (3320832851420776572573263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7db13480b879aed5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-412572502161517540969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-412572502161517540969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH5) = N3.frac (-412572502161517540969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-412572502161517540969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320832851420776572573263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH5)) = N3.frac (3320832851420776572573263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320832851420776572573263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320832851420776572573263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH5)) = q11EdgeS005G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 4 1 q11EdgeS005G021082P01AtanH5 q11EdgeS005G021082P01AtanH4 q11EdgeS005G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea1c8bad8b9c8793 : q11EdgeS005G021082P01AtanH3 = N3.frac (9033450790753565948775079257983074220262587026735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanH3_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 3 3 = q11EdgeS005G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH3 = N3.frac (9033450790753565948775079257983074220262587026735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea1c8bad8b9c8793
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH4 = N3.frac (3320832851420776572573263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7db13480b879aed5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-412572502161517540969 : Int) * (3320832851420776572573263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1370084318770836801460092064132423408356511847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH4) = N3.frac (-1370084318770836801460092064132423408356511847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1370084318770836801460092064132423408356511847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033450790753565948775079257983074220262587026735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH4)) = N3.frac (9033450790753565948775079257983074220262587026735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033450790753565948775079257983074220262587026735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033450790753565948775079257983074220262587026735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH4)) = q11EdgeS005G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 3 2 q11EdgeS005G021082P01AtanH4 q11EdgeS005G021082P01AtanH3 q11EdgeS005G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c55b203a18ca1b85 : q11EdgeS005G021082P01AtanH2 = N3.frac (2730429443760567447019095376590824577296265625881406911579360593866802491) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanH2_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 2 4 = q11EdgeS005G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH2 = N3.frac (2730429443760567447019095376590824577296265625881406911579360593866802491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c55b203a18ca1b85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH3 = N3.frac (9033450790753565948775079257983074220262587026735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea1c8bad8b9c8793
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-412572502161517540969 : Int) * (9033450790753565948775079257983074220262587026735 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-532421913699162561013588974175500374874705419613232852999799751543745 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH3) = N3.frac (-532421913699162561013588974175500374874705419613232852999799751543745) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-532421913699162561013588974175500374874705419613232852999799751543745 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2730429443760567447019095376590824577296265625881406911579360593866802491 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH3)) = N3.frac (2730429443760567447019095376590824577296265625881406911579360593866802491) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2730429443760567447019095376590824577296265625881406911579360593866802491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2730429443760567447019095376590824577296265625881406911579360593866802491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH3)) = q11EdgeS005G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 2 3 q11EdgeS005G021082P01AtanH3 q11EdgeS005G021082P01AtanH2 q11EdgeS005G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27d1e388aff6ebd2 : q11EdgeS005G021082P01AtanH1 = N3.frac (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanH1_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 1 5 = q11EdgeS005G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH1 = N3.frac (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27d1e388aff6ebd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH2 = N3.frac (2730429443760567447019095376590824577296265625881406911579360593866802491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c55b203a18ca1b85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-412572502161517540969 : Int) * (2730429443760567447019095376590824577296265625881406911579360593866802491 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-1126500107587777850101981955347303200512039696739429695269396139348211693666407923469123753779 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH2) = N3.frac (-1126500107587777850101981955347303200512039696739429695269396139348211693666407923469123753779) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-1126500107587777850101981955347303200512039696739429695269396139348211693666407923469123753779 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH2)) = N3.frac (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH2)) = q11EdgeS005G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 1 4 q11EdgeS005G021082P01AtanH2 q11EdgeS005G021082P01AtanH1 q11EdgeS005G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aab66e7c70eb60f8 : q11EdgeS005G021082P01AtanH0 = N3.frac (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanH0_exact : hsum (-q11EdgeS005G021082P01AtanDown ^ 2) 0 6 = q11EdgeS005G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge8 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (-412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P01AtanH0 = N3.frac (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab66e7c70eb60f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P01AtanH1 = N3.frac (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27d1e388aff6ebd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-412572502161517540969 : Int) * (1375583894138311298693564352099246833164512359478446925934659765152316845938387071583518158842061 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-567528089137727154534654430182808594691087483289638896246038174659767289460614146656787483840173359532550037167897109 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH1) = N3.frac (-567528089137727154534654430182808594691087483289638896246038174659767289460614146656787483840173359532550037167897109) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-567528089137727154534654430182808594691087483289638896246038174659767289460614146656787483840173359532550037167897109 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH1)) = N3.frac (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P01AtanDown ^ 2)) * q11EdgeS005G021082P01AtanH1)) = q11EdgeS005G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P01AtanDown ^ 2) 0 5 q11EdgeS005G021082P01AtanH1 q11EdgeS005G021082P01AtanH0 q11EdgeS005G021082P01AtanH1_exact hBridge33
theorem q11EdgeS005G021082P01AtanP0_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b40968421037e55 : q11EdgeS005G021082P01AtanP1 = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP1_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP1 = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b40968421037e55
  have hBridge2 : q11EdgeS005G021082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP0 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412572502161517540969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (412572502161517540969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP0 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 0 q11EdgeS005G021082P01AtanP0 q11EdgeS005G021082P01AtanP1 q11EdgeS005G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c57098b9ce557b06 : q11EdgeS005G021082P01AtanP2 = N3.frac (170216069539815396015023584916672593458961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP2_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP2 = N3.frac (170216069539815396015023584916672593458961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c57098b9ce557b06
  have hBridge2 : q11EdgeS005G021082P01AtanP1 = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b40968421037e55
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412572502161517540969 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (170216069539815396015023584916672593458961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP1 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (170216069539815396015023584916672593458961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170216069539815396015023584916672593458961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (170216069539815396015023584916672593458961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP1 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 1 q11EdgeS005G021082P01AtanP1 q11EdgeS005G021082P01AtanP2 q11EdgeS005G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5d8644a801ec6b3 : q11EdgeS005G021082P01AtanP3 = N3.frac (70226469718140507537518396220634604614472290155589214737673209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP3_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP3 = N3.frac (70226469718140507537518396220634604614472290155589214737673209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5d8644a801ec6b3
  have hBridge2 : q11EdgeS005G021082P01AtanP2 = N3.frac (170216069539815396015023584916672593458961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c57098b9ce557b06
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170216069539815396015023584916672593458961 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (70226469718140507537518396220634604614472290155589214737673209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP2 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (70226469718140507537518396220634604614472290155589214737673209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70226469718140507537518396220634604614472290155589214737673209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (70226469718140507537518396220634604614472290155589214737673209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP2 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 2 q11EdgeS005G021082P01AtanP2 q11EdgeS005G021082P01AtanP3 q11EdgeS005G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c578621d99751db7 : q11EdgeS005G021082P01AtanP4 = N3.frac (28973510329583270682111820908464143719731102673158556184057745871225589122391199521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP4_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP4 = N3.frac (28973510329583270682111820908464143719731102673158556184057745871225589122391199521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c578621d99751db7
  have hBridge2 : q11EdgeS005G021082P01AtanP3 = N3.frac (70226469718140507537518396220634604614472290155589214737673209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5d8644a801ec6b3
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70226469718140507537518396220634604614472290155589214737673209 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28973510329583270682111820908464143719731102673158556184057745871225589122391199521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP3 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (28973510329583270682111820908464143719731102673158556184057745871225589122391199521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28973510329583270682111820908464143719731102673158556184057745871225589122391199521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28973510329583270682111820908464143719731102673158556184057745871225589122391199521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP3 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 3 q11EdgeS005G021082P01AtanP3 q11EdgeS005G021082P01AtanP4 q11EdgeS005G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_711ec4f4703250e6 : q11EdgeS005G021082P01AtanP5 = N3.frac (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP5_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP5 = N3.frac (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_711ec4f4703250e6
  have hBridge2 : q11EdgeS005G021082P01AtanP4 = N3.frac (28973510329583270682111820908464143719731102673158556184057745871225589122391199521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c578621d99751db7
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28973510329583270682111820908464143719731102673158556184057745871225589122391199521 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP4 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP4 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 4 q11EdgeS005G021082P01AtanP4 q11EdgeS005G021082P01AtanP5 q11EdgeS005G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6c383334aea3878 : q11EdgeS005G021082P01AtanP6 = N3.frac (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanP6_exact : (q11EdgeS005G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P01AtanP6 = N3.frac (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6c383334aea3878
  have hBridge2 : q11EdgeS005G021082P01AtanP5 = N3.frac (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_711ec4f4703250e6
  have hBridge3 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20311880813 : Int) * (20311880813 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (412572502161517540969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P01AtanDown ^ 2) = (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanDown) := pow_two q11EdgeS005G021082P01AtanDown
  have hBridge10 : (q11EdgeS005G021082P01AtanDown ^ 2) = N3.frac (412572502161517540969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11953673653078744744336331211075977360759095929203086197239709241663146384066391098477152865878170675849 : Int) * (412572502161517540969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P01AtanP5 * (q11EdgeS005G021082P01AtanDown ^ 2)) = N3.frac (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P01AtanP5 * (q11EdgeS005G021082P01AtanDown ^ 2)) = q11EdgeS005G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P01AtanDown ^ 2) 5 q11EdgeS005G021082P01AtanP5 q11EdgeS005G021082P01AtanP6 q11EdgeS005G021082P01AtanP5_exact hBridge19
def q11EdgeS005G021082P01AtanSeries : QI := ⟨((99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Rat) / (6435 * 2 ^ 507)), ((99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G021082P01AtanShifted : QI := ⟨((99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Rat) / (6435 * 2 ^ 507)), ((99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G021082P01AtanPositive : QI := ⟨((99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Rat) / (6435 * 2 ^ 507)), ((99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G021082P01AtanValue : QI := ⟨((-40605291751 : Rat) / 1099511627776), ((-40605291749 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ab3424a4368867a2 : q11EdgeS005G021082P01AtanSeries.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1503774d353032f5 : q11EdgeS005G021082P01AtanSeries.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanSeries_exact : atser q11EdgeS005G021082P01AtanRatio = q11EdgeS005G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P01AtanRatio q11EdgeS005G021082P01AtanDown q11EdgeS005G021082P01AtanUp q11EdgeS005G021082P01AtanH0 q11EdgeS005G021082P01AtanP6 q11EdgeS005G021082P01AtanSeries
    q11EdgeS005G021082P01AtanDown_exact q11EdgeS005G021082P01AtanUp_exact q11EdgeS005G021082P01AtanH0_exact q11EdgeS005G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01AtanDown = N3.frac (20311880813) (549755813888) := by simp only [q11EdgeS005G021082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P01AtanUp = N3.frac (40623761627) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P01AtanH0 = N3.frac (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aab66e7c70eb60f8
  have hBridge7 : q11EdgeS005G021082P01AtanP6 = N3.frac (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6c383334aea3878
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (20311880813 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (20311880813 : Int) * (1247688028212639374290465335942366876750235052605055711544355896871844698431571018022947167470913954141221424695752033771 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (25342890520862112390738828345969361037669835158248676774113865140114629049987998554427177764665154880695037348662170097358902935823 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) = N3.frac (25342890520862112390738828345969361037669835158248676774113865140114629049987998554427177764665154880695037348662170097358902935823) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20311880813 : Int) * (4931757049072905696181392544480742898923854386707455908201312933969390097020499077395134880776087754443006098497215276357681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) = N3.frac (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat)) = N3.frac (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((25342890520862112390738828345969361037669835158248676774113865140114629049987998554427177764665154880695037348662170097358902935823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) - ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat))) = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((25342890520862112390738828345969361037669835158248676774113865140114629049987998554427177764665154880695037348662170097358902935823 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (100173261379441452648425234591859650736637436265369055905837737524901590640982883677826442204382859408675151074107575105780073229074653 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (99572442756595398553624684750885357556301782626168722479320399062284245645959177655079164993688924535878949620204752894657199051562245849888041202773617491 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) + ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat))) = N3.frac (99572442756595398553624684750885357556301782626168722479320399062284245645959177655079164993688924535878949620204752894657199051562245849888041202773617491) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((40623761627 : Int) * 549755813888 - (20311880813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P01AtanUp - q11EdgeS005G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((99572442756595398553624684750885357556301782626168722479320399062284245645959177655079164993688924535878949620204752894657199051562245849888041202773617491 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) + ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P01AtanUp - q11EdgeS005G021082P01AtanDown)) = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P01AtanSeries.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab3424a4368867a2
  have hBridge52 : q11EdgeS005G021082P01AtanSeries.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1503774d353032f5
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) - ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat))) = q11EdgeS005G021082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanH0) + ((q11EdgeS005G021082P01AtanDown * q11EdgeS005G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P01AtanUp - q11EdgeS005G021082P01AtanDown)) = q11EdgeS005G021082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dbf3bda10d1d31d6 : q11EdgeS005G021082P01AtanShifted.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_019c0b2729aadae4 : q11EdgeS005G021082P01AtanShifted.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanShifted_exact : atanS q11EdgeS005G021082P01AtanReduced = q11EdgeS005G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P01AtanReduced q11EdgeS005G021082P01AtanRatio q11EdgeS005G021082P01AtanIndex q11EdgeS005G021082P01AtanSeries q11EdgeS005G021082P01AtanShifted
    q11EdgeS005G021082P01AtanIndex_exact q11EdgeS005G021082P01AtanRatio_exact q11EdgeS005G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01AtanSeries.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab3424a4368867a2
  have hBridge5 : q11EdgeS005G021082P01AtanSeries.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1503774d353032f5
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G021082P01AtanSeries.lo) = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G021082P01AtanSeries.hi) = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G021082P01AtanShifted.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbf3bda10d1d31d6
  have hBridge17 : q11EdgeS005G021082P01AtanShifted.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_019c0b2729aadae4
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G021082P01AtanSeries.lo) = q11EdgeS005G021082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G021082P01AtanSeries.hi) = q11EdgeS005G021082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G021082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7bdc7c0f6f27d49 : q11EdgeS005G021082P01AtanPositive.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba8392639d5692d2 : q11EdgeS005G021082P01AtanPositive.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P01AtanPositive_exact : atanP q11EdgeS005G021082P01AtanMagnitude = q11EdgeS005G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P01AtanMagnitude q11EdgeS005G021082P01AtanReduced q11EdgeS005G021082P01AtanShifted q11EdgeS005G021082P01AtanPositive
    q11EdgeS005G021082P01AtanReduced_exact q11EdgeS005G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01AtanMagnitude = N3.frac (433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (433384620593079338857 : Int) * 1 ≤ (1 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P01AtanShifted.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbf3bda10d1d31d6
  have hBridge10 : q11EdgeS005G021082P01AtanShifted.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_019c0b2729aadae4
  have hBridge11 : q11EdgeS005G021082P01AtanPositive.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7bdc7c0f6f27d49
  have hBridge12 : q11EdgeS005G021082P01AtanPositive.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba8392639d5692d2
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt15 : (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P01AtanShifted.lo = q11EdgeS005G021082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P01AtanShifted.hi = q11EdgeS005G021082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P01AtanValue_exact : atanI q11EdgeS005G021082P01AtanArgument = q11EdgeS005G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P01AtanArgument q11EdgeS005G021082P01AtanMagnitude q11EdgeS005G021082P01AtanPositive q11EdgeS005G021082P01AtanValue
    q11EdgeS005G021082P01AtanMagnitude_exact q11EdgeS005G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01AtanArgument = N3.frac (-433384620593079338857) (11729869676425000000000) := by simp only [q11EdgeS005G021082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-433384620593079338857 : Int) * 1 < (0 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P01AtanPositive.lo = N3.frac (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7bdc7c0f6f27d49
  have hBridge10 : q11EdgeS005G021082P01AtanPositive.hi = N3.frac (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba8392639d5692d2
  have hBridge11 : (-q11EdgeS005G021082P01AtanPositive.hi) = N3.frac (-99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171) (((6435 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((6435 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (-40605291751 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) ≤ (-99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1010846443258181124432765802852899822529502232198881955388696607897823932606126018857318220897415441446203292455448142867319507359175657971764519394013609984 rfl
  have hInt14 : (-99572442759047602157296976011742361727898343316780566845537328915284572188340679991420130785372783150773184341202492921728274688565689175510138384895929171 : Int) * 1099511627776 < ((-40605291751 : Int)+1) * ((6435 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1685379932653713011059698286630057047168301488285869650412900826175599552816476318508933688749585294715839051526740536421552562512539222578401122210803613695 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P01AtanPositive.hi)) = N3.frac (-40605291751) 1099511627776 := root129_rdn_cert (-40605291751 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P01AtanPositive.lo) = N3.frac (-99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021) (((6435 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((6435 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt18 : ((-40605291749 : Int)-1) * ((6435 * 2 ^ 507 : Nat) : Int) < (-99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1010846552298430146583748718181355192368467136770196333975327714741740929870375426137228893567214336944428888101762594231106871336715123312473247143851720703 rfl
  have hInt19 : (-99572442756595398454453155985238319434360800380227668250049337159568880299179817505426590259115869694830771837865722080068799488195746495165768705989711021 : Int) * 1099511627776 ≤ (-40605291749 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1685379823613463988908715371301601677329336583714555271826269719331682555552226911229023016079786399217613455880426085057765198534999757237692394460965502976 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P01AtanPositive.lo)) = N3.frac (-40605291749) 1099511627776 := root129_rup_cert (-40605291749 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P01AtanValue.lo = N3.frac (-40605291751) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P01AtanValue.hi = N3.frac (-40605291749) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-40605291751 : Int) * 1099511627776 = (-40605291751 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P01AtanPositive.hi)) = q11EdgeS005G021082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-40605291749 : Int) * 1099511627776 = (-40605291749 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P01AtanPositive.lo)) = q11EdgeS005G021082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P01 : EV := ⟨⟨((468384409 : Rat) / 137438953472), ((3747075275 : Rat) / 1099511627776)⟩, ⟨((-111854352801 : Rat) / 1099511627776), ((-223708705599 : Rat) / 2199023255552)⟩, ⟨((-40605291751 : Rat) / 1099511627776), ((-40605291749 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082P01AtU_exact : edge q11EdgeS005G021082P01U q11EdgeS005G021082Y = q11EdgeS005G021082P01 := by
  refine q11Edge082_exact q11EdgeS005G021082P01U q11EdgeS005G021082Y q11EdgeS005G021082P01LogArgument q11EdgeS005G021082P01AtanArgument q11EdgeS005G021082P01LogValue q11EdgeS005G021082P01AtanValue q11EdgeS005G021082P01
    q11EdgeS005G021082P01LogArgument_exact q11EdgeS005G021082P01AtanArgument_exact q11EdgeS005G021082P01LogValue_exact q11EdgeS005G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P01U = N3.frac (-433384620593079338857) (12994829818341735222500) := by simp only [q11EdgeS005G021082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (12994829818341735222500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-433384620593079338857 : Int) * 1 < (0 : Int) * 12994829818341735222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P01LogValue.lo = N3.frac (-111854352801) (549755813888) := by simp only [q11EdgeS005G021082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P01LogValue.hi = N3.frac (-223708705599) (1099511627776) := by simp only [q11EdgeS005G021082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-111854352801 : Int) * (1099511627776 : Int) = (-111854352801 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) = N3.frac (-111854352801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-223708705599 : Int) * (2199023255552 : Int) = (-223708705599 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) = N3.frac (-223708705599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P01AtanValue.lo = N3.frac (-40605291751) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P01AtanValue.hi = N3.frac (-40605291749) (1099511627776) := by simp only [q11EdgeS005G021082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-223708705599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2422731961151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2422731961151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-433384620593079338857 : Int) * (-2422731961151 : Int) * (28575932972474047351054737080320000 : Int) = (1049974771782153167367158088744407 : Int) * 12994829818341735222500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (1049974771782153167367158088744407) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-40605291751 : Int) * (44649895269490698986023026688 : Int) = (-1488421188788890911469296875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.lo) = N3.frac (-1488421188788890911469296875) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1049974771782153167367158088744407 : Int) * 44649895269490698986023026688 + (-1488421188788890911469296875 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (97385210957262984026808088744407 : Int) * 28575932972474047351054737080320000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.lo)) = N3.frac (97385210957262984026808088744407) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-111854352801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1211365980577 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1211365980577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-433384620593079338857 : Int) * (-1211365980577 : Int) * (14287966486237023675527368540160000 : Int) = (524987385891726660614468663380489 : Int) * 12994829818341735222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (524987385891726660614468663380489) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-40605291749 : Int) * (44649895269490698986023026688 : Int) = (-1488421188715579225991640625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.hi) = N3.frac (-1488421188715579225991640625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((524987385891726660614468663380489 : Int) * 44649895269490698986023026688 + (-1488421188715579225991640625 : Int) * 14287966486237023675527368540160000) * (14287966486237023675527368540160000 : Int) = (48692605502741308297143663380489 : Int) * 14287966486237023675527368540160000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.hi)) = N3.frac (48692605502741308297143663380489) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt79 : (3747075272 : Int) * 28575932972474047351054737080320000 ≤ (97385210957262984026808088744407 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (97385210957262984026808088744407 : Int) * 1099511627776 < ((3747075272 : Int)+1) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.lo))) = N3.frac (3747075272) 1099511627776 := root129_rdn_cert (3747075272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14287966486237023675527368540160000 : Nat) := by decide +kernel
  have hInt83 : ((3747075275 : Int)-1) * 14287966486237023675527368540160000 < (48692605502741308297143663380489 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (48692605502741308297143663380489 : Int) * 1099511627776 ≤ (3747075275 : Int) * 14287966486237023675527368540160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.hi))) = N3.frac (3747075275) 1099511627776 := root129_rup_cert (3747075275 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P01.g.lo = N3.frac (468384409) (137438953472) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3747075272 : Int) * 137438953472 = (468384409 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.lo))) = q11EdgeS005G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P01.g.hi = N3.frac (3747075275) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3747075275 : Int) * 1099511627776 = (3747075275 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P01AtanValue.hi))) = q11EdgeS005G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P01.l.lo = N3.frac (-111854352801) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-111854352801 : Int) * 1099511627776 = (-111854352801 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.lo) = q11EdgeS005G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P01.l.hi = N3.frac (-223708705599) (2199023255552) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-223708705599 : Int) * 2199023255552 = (-223708705599 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P01LogValue.hi) = q11EdgeS005G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P01.a.lo = N3.frac (-40605291751) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-40605291751 : Int) * 1099511627776 = (-40605291751 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P01AtanValue.lo = q11EdgeS005G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P01.a.hi = N3.frac (-40605291749) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-40605291749 : Int) * 1099511627776 = (-40605291749 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P01AtanValue.hi = q11EdgeS005G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P01_exact : edge (q11EdgeS005G021082X - pinnedEdge 1) q11EdgeS005G021082Y = q11EdgeS005G021082P01 := by
  rw [q11EdgeS005G021082P01U_exact]
  exact q11EdgeS005G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
