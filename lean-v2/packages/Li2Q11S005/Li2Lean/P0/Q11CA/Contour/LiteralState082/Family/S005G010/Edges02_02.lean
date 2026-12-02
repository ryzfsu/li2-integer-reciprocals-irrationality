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

def q11EdgeS005G010082P02U : Rat := ((5374067583625180918781 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082P02LogArgument : Rat := ((196556804982660353748475607133853855318525961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082P02AtanArgument : Rat := ((5374067583625180918781 : Rat) / 12948984616150000000000)
theorem q11EdgeS005G010082P02U_exact : q11EdgeS005G010082X - pinnedEdge 2 = q11EdgeS005G010082P02U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (16 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (5374067583625180918781 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 2) = N3.frac (5374067583625180918781) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P02U = N3.frac (5374067583625180918781) (11394851455513409845000) := by simp only [q11EdgeS005G010082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5374067583625180918781 : Int) * 11394851455513409845000 = (5374067583625180918781 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 2) = q11EdgeS005G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P02LogArgument_exact : q11EdgeS005G010082P02U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P02LogArgument := by
  have hBridge1 : q11EdgeS005G010082P02U = N3.frac (5374067583625180918781) (11394851455513409845000) := by simp only [q11EdgeS005G010082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5374067583625180918781 : Int) * (5374067583625180918781 : Int) * (129842639693216074863882738618942924025000000 : Int) = (28880602393370990907653107133853855318525961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02U * q11EdgeS005G010082P02U) = N3.frac (28880602393370990907653107133853855318525961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02U ^ 2) = (q11EdgeS005G010082P02U * q11EdgeS005G010082P02U) := pow_two q11EdgeS005G010082P02U
  have hBridge8 : (q11EdgeS005G010082P02U ^ 2) = N3.frac (28880602393370990907653107133853855318525961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28880602393370990907653107133853855318525961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P02U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P02LogArgument = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 = (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P02U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P02AtanArgument_exact : q11EdgeS005G010082P02U / q11EdgeS005G010082Y = q11EdgeS005G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P02U = N3.frac (5374067583625180918781) (11394851455513409845000) := by simp only [q11EdgeS005G010082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5374067583625180918781 : Int) * 2278970291102681969 * (12948984616150000000000 : Int) = (5374067583625180918781 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02U / q11EdgeS005G010082Y) = N3.frac (5374067583625180918781) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P02AtanArgument = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5374067583625180918781 : Int) * 12948984616150000000000 = (5374067583625180918781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P02U / q11EdgeS005G010082Y) = q11EdgeS005G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P02LogK : Int := 1
def q11EdgeS005G010082P02LogDown : Rat := ((832224657121 : Rat) / 1099511627776)
def q11EdgeS005G010082P02LogUp : Rat := ((416112328561 : Rat) / 549755813888)
def q11EdgeS005G010082P02LogY : Rat := ((-267286970655 : Rat) / 1931736284897)
theorem q11EdgeS005G010082P02LogK_exact : logRed q11EdgeS005G010082P02LogArgument = q11EdgeS005G010082P02LogK := by
  have hBridge1 : q11EdgeS005G010082P02LogArgument = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-35814450163475727130712570609440840419380359 : Int) * 196556804982660353748475607133853855318525961 + (54216195180382683891214811696081283777240675 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P02LogArgument.num = (196556804982660353748475607133853855318525961 : Int) ∧ q11EdgeS005G010082P02LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-35814450163475727130712570609440840419380359) (54216195180382683891214811696081283777240675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 196556804982660353748475607133853855318525961 := by decide +kernel
  have hInt6 : (196556804982660353748475607133853855318525961 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 196556804982660353748475607133853855318525961 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (196556804982660353748475607133853855318525961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P02LogArgument / pow2z (1 : Int)) = N3.frac (196556804982660353748475607133853855318525961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (196556804982660353748475607133853855318525961 : Int) * 3 ≤ (4 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259685279386432149727765477237885848050000000 ≤ (196556804982660353748475607133853855318525961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 196556804982660353748475607133853855318525961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082P02LogDown_exact : rdn (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK) = q11EdgeS005G010082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogArgument = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (196556804982660353748475607133853855318525961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK) = N3.frac (196556804982660353748475607133853855318525961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (832224657121 : Int) * 259685279386432149727765477237885848050000000 ≤ (196556804982660353748475607133853855318525961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (196556804982660353748475607133853855318525961 : Int) * 1099511627776 < ((832224657121 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK)) = N3.frac (832224657121) 1099511627776 := root129_rdn_cert (832224657121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P02LogDown = N3.frac (832224657121) (1099511627776) := by simp only [q11EdgeS005G010082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (832224657121 : Int) * 1099511627776 = (832224657121 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK)) = q11EdgeS005G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P02LogUp_exact : rup (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK) = q11EdgeS005G010082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogArgument = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (196556804982660353748475607133853855318525961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (196556804982660353748475607133853855318525961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK) = N3.frac (196556804982660353748475607133853855318525961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((832224657122 : Int)-1) * 259685279386432149727765477237885848050000000 < (196556804982660353748475607133853855318525961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (196556804982660353748475607133853855318525961 : Int) * 1099511627776 ≤ (832224657122 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK)) = N3.frac (832224657122) 1099511627776 := root129_rup_cert (832224657122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P02LogUp = N3.frac (416112328561) (549755813888) := by simp only [q11EdgeS005G010082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (832224657122 : Int) * 549755813888 = (416112328561 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P02LogArgument / pow2z q11EdgeS005G010082P02LogK)) = q11EdgeS005G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P02LogY_exact : logCoordinate q11EdgeS005G010082P02LogDown = q11EdgeS005G010082P02LogY := by
  have hBridge1 : q11EdgeS005G010082P02LogDown = N3.frac (832224657121) (1099511627776) := by simp only [q11EdgeS005G010082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((832224657121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-267286970655 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P02LogDown - (1 : Rat)) = N3.frac (-267286970655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((832224657121 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1931736284897 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P02LogDown + (1 : Rat)) = N3.frac (1931736284897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-267286970655 : Int) * 1099511627776 * (1931736284897 : Int) = (-267286970655 : Int) * 1099511627776 * (1931736284897 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P02LogDown - (1 : Rat)) / (q11EdgeS005G010082P02LogDown + (1 : Rat))) = N3.frac (-267286970655) (1931736284897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P02LogDown = ((q11EdgeS005G010082P02LogDown - (1 : Rat)) / (q11EdgeS005G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P02LogDown = N3.frac (-267286970655) (1931736284897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-267286970655 : Int) * 1931736284897 = (-267286970655 : Int) * 1931736284897 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P02LogDown = q11EdgeS005G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P02LogH0 : Rat := ((56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748 : Rat) / 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773)
def q11EdgeS005G010082P02LogH1 : Rat := ((15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717 : Rat) / 44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191)
def q11EdgeS005G010082P02LogH2 : Rat := ((4056627664040096392015761841097134625435817462493260642694959550222257216608 : Rat) / 20005423727085441648125746181484482241568860805426463631686654360267475113665)
def q11EdgeS005G010082P02LogH3 : Rat := ((155490233192423170412264973521667897254247679063991 : Rat) / 1072215485202073521444789235706108969930658464357837)
def q11EdgeS005G010082P02LogH4 : Rat := ((41690636740401640533467924 : Rat) / 369428902364378691479760291)
def q11EdgeS005G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P02LogP1 : Rat := ((71442324681926831129025 : Rat) / 3731605074387663550300609)
def q11EdgeS005G010082P02LogP2 : Rat := ((5104005755957851692650382721873779756197450625 : Rat) / 13924876431195760018763496567611804804294265770881)
def q11EdgeS005G010082P02LogP3 : Rat := ((364642036395564242194918578139631755555655917350697048028595441890625 : Rat) / 51962139550871277008118821250609044783295742351757048393991310026668766529)
def q11EdgeS005G010082P02LogP4 : Rat := ((26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625 : Rat) / 193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161)
def q11EdgeS005G010082P02LogP5 : Rat := ((1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625 : Rat) / 723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049)
def q11EdgeS005G010082P02LogP6 : Rat := ((132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625 : Rat) / 2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841)
theorem q11EdgeS005G010082P02LogH6_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 6 0 = q11EdgeS005G010082P02LogH6 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P02LogH5_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 5 1 = q11EdgeS005G010082P02LogH5 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3731605074387663550300609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH6)) = q11EdgeS005G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 5 0 q11EdgeS005G010082P02LogH6 q11EdgeS005G010082P02LogH5 q11EdgeS005G010082P02LogH6_exact hBridge32
theorem q11EdgeS005G010082P02LogH4_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 4 2 = q11EdgeS005G010082P02LogH4 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH4 = N3.frac (41690636740401640533467924) (369428902364378691479760291) := by simp only [q11EdgeS005G010082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41047655818264299053306699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (1 : Int) * (41047655818264299053306699 : Int) = (71442324681926831129025 : Int) * 3731605074387663550300609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH5) = N3.frac (71442324681926831129025) (41047655818264299053306699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41047655818264299053306699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (369428902364378691479760291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41047655818264299053306699 + (71442324681926831129025 : Int) * 9) * (369428902364378691479760291 : Int) = (41690636740401640533467924 : Int) * 9 * 41047655818264299053306699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH5)) = N3.frac (41690636740401640533467924) (369428902364378691479760291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369428902364378691479760291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (369428902364378691479760291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41690636740401640533467924 : Int) * 369428902364378691479760291 = (41690636740401640533467924 : Int) * 369428902364378691479760291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH5)) = q11EdgeS005G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 4 1 q11EdgeS005G010082P02LogH5 q11EdgeS005G010082P02LogH4 q11EdgeS005G010082P02LogH5_exact hBridge32
theorem q11EdgeS005G010082P02LogH3_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 3 3 = q11EdgeS005G010082P02LogH3 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH3 = N3.frac (155490233192423170412264973521667897254247679063991) (1072215485202073521444789235706108969930658464357837) := by simp only [q11EdgeS005G010082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH4 = N3.frac (41690636740401640533467924) (369428902364378691479760291) := by simp only [q11EdgeS005G010082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (369428902364378691479760291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153173640743153360206398462243729852847236923479691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (41690636740401640533467924 : Int) * (153173640743153360206398462243729852847236923479691 : Int) = (330941778467115743695215896848292058144393654900 : Int) * 3731605074387663550300609 * 369428902364378691479760291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH4) = N3.frac (330941778467115743695215896848292058144393654900) (153173640743153360206398462243729852847236923479691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153173640743153360206398462243729852847236923479691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1072215485202073521444789235706108969930658464357837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153173640743153360206398462243729852847236923479691 + (330941778467115743695215896848292058144393654900 : Int) * 7) * (1072215485202073521444789235706108969930658464357837 : Int) = (155490233192423170412264973521667897254247679063991 : Int) * 7 * 153173640743153360206398462243729852847236923479691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH4)) = N3.frac (155490233192423170412264973521667897254247679063991) (1072215485202073521444789235706108969930658464357837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1072215485202073521444789235706108969930658464357837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1072215485202073521444789235706108969930658464357837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (155490233192423170412264973521667897254247679063991 : Int) * 1072215485202073521444789235706108969930658464357837 = (155490233192423170412264973521667897254247679063991 : Int) * 1072215485202073521444789235706108969930658464357837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH4)) = q11EdgeS005G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 3 2 q11EdgeS005G010082P02LogH4 q11EdgeS005G010082P02LogH3 q11EdgeS005G010082P02LogH4_exact hBridge32
theorem q11EdgeS005G010082P02LogH2_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 2 4 = q11EdgeS005G010082P02LogH2 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH2 = N3.frac (4056627664040096392015761841097134625435817462493260642694959550222257216608) (20005423727085441648125746181484482241568860805426463631686654360267475113665) := by simp only [q11EdgeS005G010082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH3 = N3.frac (155490233192423170412264973521667897254247679063991) (1072215485202073521444789235706108969930658464357837) := by simp only [q11EdgeS005G010082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1072215485202073521444789235706108969930658464357837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4001084745417088329625149236296896448313772161085292726337330872053495022733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (155490233192423170412264973521667897254247679063991 : Int) * (4001084745417088329625149236296896448313772161085292726337330872053495022733 : Int) = (11108583724601612478122520960047635424409060281593583271525735633752438775 : Int) * 3731605074387663550300609 * 1072215485202073521444789235706108969930658464357837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH3) = N3.frac (11108583724601612478122520960047635424409060281593583271525735633752438775) (4001084745417088329625149236296896448313772161085292726337330872053495022733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4001084745417088329625149236296896448313772161085292726337330872053495022733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20005423727085441648125746181484482241568860805426463631686654360267475113665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4001084745417088329625149236296896448313772161085292726337330872053495022733 + (11108583724601612478122520960047635424409060281593583271525735633752438775 : Int) * 5) * (20005423727085441648125746181484482241568860805426463631686654360267475113665 : Int) = (4056627664040096392015761841097134625435817462493260642694959550222257216608 : Int) * 5 * 4001084745417088329625149236296896448313772161085292726337330872053495022733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH3)) = N3.frac (4056627664040096392015761841097134625435817462493260642694959550222257216608) (20005423727085441648125746181484482241568860805426463631686654360267475113665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20005423727085441648125746181484482241568860805426463631686654360267475113665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20005423727085441648125746181484482241568860805426463631686654360267475113665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4056627664040096392015761841097134625435817462493260642694959550222257216608 : Int) * 20005423727085441648125746181484482241568860805426463631686654360267475113665 = (4056627664040096392015761841097134625435817462493260642694959550222257216608 : Int) * 20005423727085441648125746181484482241568860805426463631686654360267475113665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH3)) = q11EdgeS005G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 2 3 q11EdgeS005G010082P02LogH3 q11EdgeS005G010082P02LogH2 q11EdgeS005G010082P02LogH3_exact hBridge32
theorem q11EdgeS005G010082P02LogH1_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 1 5 = q11EdgeS005G010082P02LogH1 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH1 = N3.frac (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717) (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191) := by simp only [q11EdgeS005G010082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH2 = N3.frac (4056627664040096392015761841097134625435817462493260642694959550222257216608) (20005423727085441648125746181484482241568860805426463631686654360267475113665) := by simp only [q11EdgeS005G010082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20005423727085441648125746181484482241568860805426463631686654360267475113665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (4056627664040096392015761841097134625435817462493260642694959550222257216608 : Int) * (14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397 : Int) = (57962982137607792687764608890622723742386512442335633158241694076412558452042656469560149324169440 : Int) * 3731605074387663550300609 * 20005423727085441648125746181484482241568860805426463631686654360267475113665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH2) = N3.frac (57962982137607792687764608890622723742386512442335633158241694076412558452042656469560149324169440) (14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397 + (57962982137607792687764608890622723742386512442335633158241694076412558452042656469560149324169440 : Int) * 3) * (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 : Int) = (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717 : Int) * 3 * 14930468139053479774597388184933864784883181158295505858664328484424463770820600513779134567438744397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH2)) = N3.frac (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717) (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717 : Int) * 44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 = (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717 : Int) * 44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH2)) = q11EdgeS005G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 1 4 q11EdgeS005G010082P02LogH2 q11EdgeS005G010082P02LogH1 q11EdgeS005G010082P02LogH2_exact hBridge32
theorem q11EdgeS005G010082P02LogH0_exact : hsum (q11EdgeS005G010082P02LogY ^ 2) 0 6 = q11EdgeS005G010082P02LogH0 := by
  have hBridge1 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge8 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P02LogH0 = N3.frac (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748) (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773) := by simp only [q11EdgeS005G010082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P02LogH1 = N3.frac (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717) (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191) := by simp only [q11EdgeS005G010082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71442324681926831129025 : Int) * (15104357085466303152660682011605732956110340695622512758139053566653701446176728483187815015411252717 : Int) * (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) = (359696794337215228149292615155202133617653310822355116573145435876586099727774561868279927587910524556904622469128902936975 : Int) * 3731605074387663550300609 * 44791404417160439323792164554801594354649543474886517575992985453273391312461801541337403702316233191 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH1) = N3.frac (359696794337215228149292615155202133617653310822355116573145435876586099727774561868279927587910524556904622469128902936975) (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 + (359696794337215228149292615155202133617653310822355116573145435876586099727774561868279927587910524556904622469128902936975 : Int) * 1) * (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) = (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748 : Int) * 1 * 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH1)) = N3.frac (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748) (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748 : Int) * 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 = (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748 : Int) * 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P02LogY ^ 2) * q11EdgeS005G010082P02LogH1)) = q11EdgeS005G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 0 5 q11EdgeS005G010082P02LogH1 q11EdgeS005G010082P02LogH0 q11EdgeS005G010082P02LogH1_exact hBridge32
theorem q11EdgeS005G010082P02LogP0_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P02LogP0 := by
  have hBridge1 : q11EdgeS005G010082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P02LogP1_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P02LogP1 := by
  have hBridge1 : q11EdgeS005G010082P02LogP1 = N3.frac (71442324681926831129025) (3731605074387663550300609) := by simp only [q11EdgeS005G010082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (71442324681926831129025 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP0 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71442324681926831129025 : Int) * 3731605074387663550300609 = (71442324681926831129025 : Int) * 3731605074387663550300609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP0 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 0 q11EdgeS005G010082P02LogP0 q11EdgeS005G010082P02LogP1 q11EdgeS005G010082P02LogP0_exact hBridge19
theorem q11EdgeS005G010082P02LogP2_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P02LogP2 := by
  have hBridge1 : q11EdgeS005G010082P02LogP2 = N3.frac (5104005755957851692650382721873779756197450625) (13924876431195760018763496567611804804294265770881) := by simp only [q11EdgeS005G010082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP1 = N3.frac (71442324681926831129025) (3731605074387663550300609) := by simp only [q11EdgeS005G010082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13924876431195760018763496567611804804294265770881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71442324681926831129025 : Int) * (71442324681926831129025 : Int) * (13924876431195760018763496567611804804294265770881 : Int) = (5104005755957851692650382721873779756197450625 : Int) * 3731605074387663550300609 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP1 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (5104005755957851692650382721873779756197450625) (13924876431195760018763496567611804804294265770881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13924876431195760018763496567611804804294265770881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13924876431195760018763496567611804804294265770881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5104005755957851692650382721873779756197450625 : Int) * 13924876431195760018763496567611804804294265770881 = (5104005755957851692650382721873779756197450625 : Int) * 13924876431195760018763496567611804804294265770881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP1 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 1 q11EdgeS005G010082P02LogP1 q11EdgeS005G010082P02LogP2 q11EdgeS005G010082P02LogP1_exact hBridge19
theorem q11EdgeS005G010082P02LogP3_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P02LogP3 := by
  have hBridge1 : q11EdgeS005G010082P02LogP3 = N3.frac (364642036395564242194918578139631755555655917350697048028595441890625) (51962139550871277008118821250609044783295742351757048393991310026668766529) := by simp only [q11EdgeS005G010082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP2 = N3.frac (5104005755957851692650382721873779756197450625) (13924876431195760018763496567611804804294265770881) := by simp only [q11EdgeS005G010082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (13924876431195760018763496567611804804294265770881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51962139550871277008118821250609044783295742351757048393991310026668766529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5104005755957851692650382721873779756197450625 : Int) * (71442324681926831129025 : Int) * (51962139550871277008118821250609044783295742351757048393991310026668766529 : Int) = (364642036395564242194918578139631755555655917350697048028595441890625 : Int) * 13924876431195760018763496567611804804294265770881 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP2 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (364642036395564242194918578139631755555655917350697048028595441890625) (51962139550871277008118821250609044783295742351757048393991310026668766529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51962139550871277008118821250609044783295742351757048393991310026668766529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51962139550871277008118821250609044783295742351757048393991310026668766529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (364642036395564242194918578139631755555655917350697048028595441890625 : Int) * 51962139550871277008118821250609044783295742351757048393991310026668766529 = (364642036395564242194918578139631755555655917350697048028595441890625 : Int) * 51962139550871277008118821250609044783295742351757048393991310026668766529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP2 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 2 q11EdgeS005G010082P02LogP2 q11EdgeS005G010082P02LogP3 q11EdgeS005G010082P02LogP2_exact hBridge19
theorem q11EdgeS005G010082P02LogP4_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P02LogP4 := by
  have hBridge1 : q11EdgeS005G010082P02LogP4 = N3.frac (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625) (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161) := by simp only [q11EdgeS005G010082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP3 = N3.frac (364642036395564242194918578139631755555655917350697048028595441890625) (51962139550871277008118821250609044783295742351757048393991310026668766529) := by simp only [q11EdgeS005G010082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (51962139550871277008118821250609044783295742351757048393991310026668766529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (364642036395564242194918578139631755555655917350697048028595441890625 : Int) * (71442324681926831129025 : Int) * (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 : Int) = (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625 : Int) * 51962139550871277008118821250609044783295742351757048393991310026668766529 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP3 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625) (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625 : Int) * 193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 = (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625 : Int) * 193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP3 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 3 q11EdgeS005G010082P02LogP3 q11EdgeS005G010082P02LogP4 q11EdgeS005G010082P02LogP3_exact hBridge19
theorem q11EdgeS005G010082P02LogP5_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P02LogP5 := by
  have hBridge1 : q11EdgeS005G010082P02LogP5 = N3.frac (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625) (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049) := by simp only [q11EdgeS005G010082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP4 = N3.frac (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625) (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161) := by simp only [q11EdgeS005G010082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26050874756850881129365569095905875764080298197386791237029735163841777503908081749312890625 : Int) * (71442324681926831129025 : Int) * (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 : Int) = (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625 : Int) * 193902183624071165903862184219920321881599755302539037125510759537980048971696110568560189187516161 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP4 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625) (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625 : Int) * 723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 = (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625 : Int) * 723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP4 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 4 q11EdgeS005G010082P02LogP4 q11EdgeS005G010082P02LogP5 q11EdgeS005G010082P02LogP4_exact hBridge19
theorem q11EdgeS005G010082P02LogP6_exact : (q11EdgeS005G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P02LogP6 := by
  have hBridge1 : q11EdgeS005G010082P02LogP6 = N3.frac (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625) (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841) := by simp only [q11EdgeS005G010082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P02LogP5 = N3.frac (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625) (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049) := by simp only [q11EdgeS005G010082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge10 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge9.trans hBridge8
  have hInt11 : (723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1861135052627152340408051925402743161640193712512560092615686641653465245575763140714711954447428679060955087890625 : Int) * (71442324681926831129025 : Int) * (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 : Int) = (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625 : Int) * 723566372346432480138695957975755987165733274158042744880849753120918500470502058111198435132068401275609354567101595642049 * 3731605074387663550300609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P02LogP5 * (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625) (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625 : Int) * 2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 = (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625 : Int) * 2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P02LogP5 * (q11EdgeS005G010082P02LogY ^ 2)) = q11EdgeS005G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02LogY ^ 2) 5 q11EdgeS005G010082P02LogP5 q11EdgeS005G010082P02LogP6 q11EdgeS005G010082P02LogP5_exact hBridge19
def q11EdgeS005G010082P02LogPositive : QI := ⟨((56986068643 : Rat) / 137438953472), ((455888549177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P02LogPositive_exact : logPos q11EdgeS005G010082P02LogArgument q11EdgeS005G010082P02LogK = q11EdgeS005G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P02LogArgument q11EdgeS005G010082P02LogK q11EdgeS005G010082P02LogDown q11EdgeS005G010082P02LogUp q11EdgeS005G010082P02LogY q11EdgeS005G010082P02LogH0 q11EdgeS005G010082P02LogP6 q11EdgeS005G010082P02LogPositive
    q11EdgeS005G010082P02LogDown_exact q11EdgeS005G010082P02LogUp_exact q11EdgeS005G010082P02LogY_exact q11EdgeS005G010082P02LogH0_exact q11EdgeS005G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02LogDown = N3.frac (832224657121) (1099511627776) := by simp only [q11EdgeS005G010082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P02LogUp = N3.frac (416112328561) (549755813888) := by simp only [q11EdgeS005G010082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P02LogY = N3.frac (-267286970655) (1931736284897) := by simp only [q11EdgeS005G010082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P02LogH0 = N3.frac (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748) (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773) := by simp only [q11EdgeS005G010082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P02LogP6 = N3.frac (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625) (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841) := by simp only [q11EdgeS005G010082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (832224657121 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1931736284897 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-267286970655 : Int) * 1 < (0 : Int) * 1931736284897 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P02LogY) = N3.frac (267286970655) (1931736284897) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-267286970655) (1931736284897))
  have hInt18 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-267286970655 : Int) * (56074307465012516198828881379288413145379115420991646472398576426187310635956433036430559432757177422778824924135951767374748 : Int) * (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) = (-14987931773900247856444087362592338009170463872380452181668132564690102471486256504866887485048601127542912306052908741276789655064019940 : Int) * 1931736284897 * 55714610670675300970679588764133211011761462110169291355825430990310724536228658474562279505169266898221920301666822864437773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0) = N3.frac (-14987931773900247856444087362592338009170463872380452181668132564690102471486256504866887485048601127542912306052908741276789655064019940) (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14987931773900247856444087362592338009170463872380452181668132564690102471486256504866887485048601127542912306052908741276789655064019940 : Int) * (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) = (-29975863547800495712888174725184676018340927744760904363336265129380204942972513009733774970097202255085824612105817482553579310128039880 : Int) * 1 * 107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) = N3.frac (-29975863547800495712888174725184676018340927744760904363336265129380204942972513009733774970097202255085824612105817482553579310128039880) (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5215811497390743354222712800598489825899436607393048397364273317051514335351685915778767529508221960595457256319013264730242327678819029512409588258127707777377 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267286970655 : Int) * (132963814706703997441975508077361034537173033231392169236561037946893518178682360869653325280909878061231874271663152046920111074462890625 : Int) * (5215811497390743354222712800598489825899436607393048397364273317051514335351685915778767529508221960595457256319013264730242327678819029512409588258127707777377 : Int) = (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 1931736284897 * 2700063946704221037465912469236181899555074797928342015665400489521296425703563075964188624397316939619623545612404588615117306400949088178310707841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) = N3.frac (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375) (5215811497390743354222712800598489825899436607393048397364273317051514335351685915778767529508221960595457256319013264730242327678819029512409588258127707777377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1931736284897 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-267286970655 : Int) * (-267286970655 : Int) * (3731605074387663550300609 : Int) = (71442324681926831129025 : Int) * 1931736284897 * 1931736284897 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) = N3.frac (71442324681926831129025) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P02LogY ^ 2) = (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogY) := pow_two q11EdgeS005G010082P02LogY
  have hBridge39 : (q11EdgeS005G010082P02LogY ^ 2) = N3.frac (71442324681926831129025) (3731605074387663550300609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3731605074387663550300609 - (71442324681926831129025 : Int) * 1) * (3731605074387663550300609 : Int) = (3660162749705736719171584 : Int) * 1 * 3731605074387663550300609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2)) = N3.frac (3660162749705736719171584) (3731605074387663550300609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5215811497390743354222712800598489825899436607393048397364273317051514335351685915778767529508221960595457256319013264730242327678819029512409588258127707777377 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3731605074387663550300609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5115953744212652023228566587829399308072972886678547381088696455032749324852634615895452739924216973674617200474222441847389909738321627090664731214225763991552 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3660162749705736719171584 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 3731605074387663550300609 * (5115953744212652023228566587829399308072972886678547381088696455032749324852634615895452739924216973674617200474222441847389909738321627090664731214225763991552 : Int) = (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 5215811497390743354222712800598489825899436607393048397364273317051514335351685915778767529508221960595457256319013264730242327678819029512409588258127707777377 * (3660162749705736719171584 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))) = N3.frac (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375) (5115953744212652023228566587829399308072972886678547381088696455032749324852634615895452739924216973674617200474222441847389909738321627090664731214225763991552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5115953744212652023228566587829399308072972886678547381088696455032749324852634615895452739924216973674617200474222441847389909738321627090664731214225763991552 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * (2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 : Int) = (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 1 * 5115953744212652023228566587829399308072972886678547381088696455032749324852634615895452739924216973674617200474222441847389909738321627090664731214225763991552 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2)))) = N3.frac (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375) (2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((416112328561 : Int) * 1099511627776 - (832224657121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (832224657121 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (832224657121 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (832224657121 : Int) = (1 : Int) * 1099511627776 * (832224657121 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) / q11EdgeS005G010082P02LogDown) = N3.frac (1) (832224657121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29975863547800495712888174725184676018340927744760904363336265129380204942972513009733774970097202255085824612105817482553579310128039880 : Int) * 2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 - (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381) * (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) = (-4987115416063386597887236105831281064704182973238264655832998792597245762349577662197665090304681753455527266473815552843442104786357635116177386126476097936985 : Int) * 107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 * 2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) = N3.frac (-4987115416063386597887236105831281064704182973238264655832998792597245762349577662197665090304681753455527266473815552843442104786357635116177386126476097936985) (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4987115416063386597887236105831281064704182973238264655832998792597245762349577662197665090304681753455527266473815552843442104786357635116177386126476097936985 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432) * (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Int) = (3540165797139619448576986203255826605876304412275433310876847647098964106159669114509231537670950167900317724909668120078497782903991739926305699824822859885304015416126158547 : Int) * 17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogK : Rat) * L2.lo)) = N3.frac (3540165797139619448576986203255826605876304412275433310876847647098964106159669114509231537670950167900317724909668120078497782903991739926305699824822859885304015416126158547) (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29975863547800495712888174725184676018340927744760904363336265129380204942972513009733774970097202255085824612105817482553579310128039880 : Int) * 2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 + (35539495239687648796044502692702314308177810039976458563529483902827669241835181236333148634381728209052112271600678419209938911889303166370849609375 : Int) * 107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381) * (1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312 : Int) = (-453374128687803060411964456607878002455122779356706846843029852064348453428180935710179322999637970234016642867916907367366600628856226395429740163389473036885 : Int) * 107625935031453059439277926724574432642275457388655257007437394160096690619270692004953152989567403145112250938591089916830399473656214381 * 2557976872106326011614283293914699654036486443339273690544348227516374662426317307947726369962108486837308600237111220923694954869160813545332365607112881995776 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) = N3.frac (-453374128687803060411964456607878002455122779356706846843029852064348453428180935710179322999637970234016642867916907367366600628856226395429740163389473036885) (1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (832224657121 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-453374128687803060411964456607878002455122779356706846843029852064348453428180935710179322999637970234016642867916907367366600628856226395429740163389473036885 : Int) * 832224657121 + (1 : Int) * 1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312) * (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) = (-4987115415544318034164818663569818798816713611750069868570423778542751693202466723966818918806865674338149832241967509592354484537326822534490763996507597906343 : Int) * 1627803464067662007390907550672990688932309554852265075800948872055874785180383741421280417248614491623741836514525322405987698553102335892484232659071833997312 * 832224657121 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) / q11EdgeS005G010082P02LogDown)) = N3.frac (-4987115415544318034164818663569818798816713611750069868570423778542751693202466723966818918806865674338149832241967509592354484537326822534490763996507597906343) (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4987115415544318034164818663569818798816713611750069868570423778542751693202466723966818918806865674338149832241967509592354484537326822534490763996507597906343 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432) * (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Int) = (3540165797387130627423499608276638901775108764342235185438553436263444785185758485152590146934751885788678472638770637520699769431763971566240471750774162282774168537716672813 : Int) * 17905838104744282081299983057402897578255405103374915833810437592614622636984221155634084589734759407861160201659778546465864684084125694817326559249790173970432 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) / q11EdgeS005G010082P02LogDown)) + ((q11EdgeS005G010082P02LogK : Rat) * L2.hi)) = N3.frac (3540165797387130627423499608276638901775108764342235185438553436263444785185758485152590146934751885788678472638770637520699769431763971566240471750774162282774168537716672813) (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (455888549144 : Int) * 8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 ≤ (3540165797139619448576986203255826605876304412275433310876847647098964106159669114509231537670950167900317724909668120078497782903991739926305699824822859885304015416126158547 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3540165797139619448576986203255826605876304412275433310876847647098964106159669114509231537670950167900317724909668120078497782903991739926305699824822859885304015416126158547 : Int) * 1099511627776 < ((455888549144 : Int)+1) * 8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogK : Rat) * L2.lo))) = N3.frac (455888549144) 1099511627776 := root129_rdn_cert (455888549144 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((455888549177 : Int)-1) * 8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 < (3540165797387130627423499608276638901775108764342235185438553436263444785185758485152590146934751885788678472638770637520699769431763971566240471750774162282774168537716672813 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3540165797387130627423499608276638901775108764342235185438553436263444785185758485152590146934751885788678472638770637520699769431763971566240471750774162282774168537716672813 : Int) * 1099511627776 ≤ (455888549177 : Int) * 8538168957111493149423591164304207600715353538215120236306399151141463583461866929833452505938892082148151493863953850968296377222121093186057357430358016000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) / q11EdgeS005G010082P02LogDown)) + ((q11EdgeS005G010082P02LogK : Rat) * L2.hi))) = N3.frac (455888549177) 1099511627776 := root129_rup_cert (455888549177 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P02LogPositive.lo = N3.frac (56986068643) (137438953472) := by simp only [q11EdgeS005G010082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P02LogPositive.hi = N3.frac (455888549177) (1099511627776) := by simp only [q11EdgeS005G010082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (455888549144 : Int) * 137438953472 = (56986068643 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogK : Rat) * L2.lo))) = q11EdgeS005G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (455888549177 : Int) * 1099511627776 = (455888549177 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P02LogY * q11EdgeS005G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P02LogY) * q11EdgeS005G010082P02LogP6) / ((1 : Rat) - (q11EdgeS005G010082P02LogY ^ 2))))) + ((q11EdgeS005G010082P02LogUp - q11EdgeS005G010082P02LogDown) / q11EdgeS005G010082P02LogDown)) + ((q11EdgeS005G010082P02LogK : Rat) * L2.hi))) = q11EdgeS005G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P02LogValue : QI := ⟨((56986068643 : Rat) / 137438953472), ((455888549177 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P02LogValue_exact : logI q11EdgeS005G010082P02LogArgument = q11EdgeS005G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P02LogArgument q11EdgeS005G010082P02LogK q11EdgeS005G010082P02LogPositive q11EdgeS005G010082P02LogValue q11EdgeS005G010082P02LogK_exact q11EdgeS005G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02LogArgument = N3.frac (196556804982660353748475607133853855318525961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (196556804982660353748475607133853855318525961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P02LogPositive.lo = N3.frac (56986068643) (137438953472) := by simp only [q11EdgeS005G010082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P02LogPositive.hi = N3.frac (455888549177) (1099511627776) := by simp only [q11EdgeS005G010082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P02LogValue.lo = N3.frac (56986068643) (137438953472) := by simp only [q11EdgeS005G010082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P02LogValue.hi = N3.frac (455888549177) (1099511627776) := by simp only [q11EdgeS005G010082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (56986068643 : Int) * 137438953472 = (56986068643 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P02LogPositive.lo = q11EdgeS005G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (455888549177 : Int) * 1099511627776 = (455888549177 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P02LogPositive.hi = q11EdgeS005G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P02AtanMagnitude : Rat := ((5374067583625180918781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P02AtanReduced : Rat := ((5374067583625180918781 : Rat) / 12948984616150000000000)
def q11EdgeS005G010082P02AtanRatio : Rat := ((-2200849448899638162438 : Rat) / 31272036815925180918781)
def q11EdgeS005G010082P02AtanDown : Rat := ((-38690469289 : Rat) / 549755813888)
def q11EdgeS005G010082P02AtanUp : Rat := ((-77380938577 : Rat) / 1099511627776)
def q11EdgeS005G010082P02AtanIndex : Nat := 2
theorem q11EdgeS005G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P02AtanArgument = q11EdgeS005G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P02AtanArgument = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12948984616150000000000 ≤ (5374067583625180918781 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P02AtanMagnitude = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5374067583625180918781 : Int) * 12948984616150000000000 = (5374067583625180918781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P02AtanArgument = q11EdgeS005G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P02AtanMagnitude = q11EdgeS005G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P02AtanMagnitude = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5374067583625180918781 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P02AtanReduced = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5374067583625180918781 : Int) * 12948984616150000000000 = (5374067583625180918781 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P02AtanMagnitude = q11EdgeS005G010082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P02AtanIndex_exact : atIdx q11EdgeS005G010082P02AtanReduced = q11EdgeS005G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P02AtanReduced = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12948984616150000000000 ≤ (5374067583625180918781 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 12948984616150000000000 ≤ (5374067583625180918781 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (5374067583625180918781 : Int) * 8 < (5 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G010082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G010082P02AtanIndex]
theorem q11EdgeS005G010082P02AtanRatio_exact : (q11EdgeS005G010082P02AtanReduced - (q11EdgeS005G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P02AtanReduced * ((q11EdgeS005G010082P02AtanIndex : Rat) / 4)) = q11EdgeS005G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P02AtanReduced = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G010082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G010082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5374067583625180918781 : Int) * 2 - (1 : Int) * 12948984616150000000000) * (12948984616150000000000 : Int) = (-1100424724449819081219 : Int) * 12948984616150000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P02AtanReduced - ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1100424724449819081219) (12948984616150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25897969232300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5374067583625180918781 : Int) * (1 : Int) * (25897969232300000000000 : Int) = (5374067583625180918781 : Int) * 12948984616150000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P02AtanReduced * ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5374067583625180918781) (25897969232300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25897969232300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25897969232300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 25897969232300000000000 + (5374067583625180918781 : Int) * 1) * (25897969232300000000000 : Int) = (31272036815925180918781 : Int) * 1 * 25897969232300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P02AtanReduced * ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (31272036815925180918781) (25897969232300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12948984616150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (25897969232300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31272036815925180918781 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31272036815925180918781 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1100424724449819081219 : Int) * 25897969232300000000000 * (31272036815925180918781 : Int) = (-2200849448899638162438 : Int) * 12948984616150000000000 * (31272036815925180918781 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P02AtanReduced - ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P02AtanReduced * ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2200849448899638162438) (31272036815925180918781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P02AtanRatio = N3.frac (-2200849448899638162438) (31272036815925180918781) := by simp only [q11EdgeS005G010082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (31272036815925180918781 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (31272036815925180918781 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2200849448899638162438 : Int) * 31272036815925180918781 = (-2200849448899638162438 : Int) * 31272036815925180918781 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P02AtanReduced - ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P02AtanReduced * ((q11EdgeS005G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P02AtanDown_exact : rdn q11EdgeS005G010082P02AtanRatio = q11EdgeS005G010082P02AtanDown := by
  have hBridge1 : q11EdgeS005G010082P02AtanRatio = N3.frac (-2200849448899638162438) (31272036815925180918781) := by simp only [q11EdgeS005G010082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31272036815925180918781 : Nat) := by decide +kernel
  have hInt3 : (-77380938578 : Int) * 31272036815925180918781 ≤ (-2200849448899638162438 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2200849448899638162438 : Int) * 1099511627776 < ((-77380938578 : Int)+1) * 31272036815925180918781 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P02AtanRatio) = N3.frac (-77380938578) 1099511627776 := root129_rdn_cert (-77380938578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-77380938578 : Int) * 549755813888 = (-38690469289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P02AtanRatio) = q11EdgeS005G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P02AtanUp_exact : rup q11EdgeS005G010082P02AtanRatio = q11EdgeS005G010082P02AtanUp := by
  have hBridge1 : q11EdgeS005G010082P02AtanRatio = N3.frac (-2200849448899638162438) (31272036815925180918781) := by simp only [q11EdgeS005G010082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (31272036815925180918781 : Nat) := by decide +kernel
  have hInt3 : ((-77380938577 : Int)-1) * 31272036815925180918781 < (-2200849448899638162438 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2200849448899638162438 : Int) * 1099511627776 ≤ (-77380938577 : Int) * 31272036815925180918781 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P02AtanRatio) = N3.frac (-77380938577) 1099511627776 := root129_rup_cert (-77380938577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P02AtanUp = N3.frac (-77380938577) (1099511627776) := by simp only [q11EdgeS005G010082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-77380938577 : Int) * 1099511627776 = (-77380938577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P02AtanRatio) = q11EdgeS005G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P02AtanH0 : Rat := ((8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G010082P02AtanH1 : Rat := ((9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G010082P02AtanH2 : Rat := ((19064215548763559293698410464620704132798991113805580855858589211079672117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G010082P02AtanH3 : Rat := ((9008345745418517492664163724023943551321608864799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G010082P02AtanH4 : Rat := ((3311073432216002760952295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P02AtanP1 : Rat := ((1496952413803052165521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G010082P02AtanP2 : Rat := ((2240866529190784323527965484893967581201441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G010082P02AtanP3 : Rat := ((3354470559882612249377947116358331573070716023180520605975715761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G010082P02AtanP4 : Rat := ((5021482801647552250739848759236317537935269703702829205796720234364043008009020476481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G010082P02AtanP5 : Rat := ((7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G010082P02AtanP6 : Rat := ((11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G010082P02AtanH6_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 6 0 = q11EdgeS005G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P02AtanH5_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 5 1 = q11EdgeS005G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1496952413803052165521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH6)) = q11EdgeS005G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 5 0 q11EdgeS005G010082P02AtanH6 q11EdgeS005G010082P02AtanH5 q11EdgeS005G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef862fc7e7b47168 : q11EdgeS005G010082P02AtanH4 = N3.frac (3311073432216002760952295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanH4_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 4 2 = q11EdgeS005G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH4 = N3.frac (3311073432216002760952295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef862fc7e7b47168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1496952413803052165521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1496952413803052165521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH5) = N3.frac (-1496952413803052165521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1496952413803052165521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311073432216002760952295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH5)) = N3.frac (3311073432216002760952295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311073432216002760952295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311073432216002760952295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH5)) = q11EdgeS005G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 4 1 q11EdgeS005G010082P02AtanH5 q11EdgeS005G010082P02AtanH4 q11EdgeS005G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec31f7a8bbb80dfb : q11EdgeS005G010082P02AtanH3 = N3.frac (9008345745418517492664163724023943551321608864799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanH3_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 3 3 = q11EdgeS005G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH3 = N3.frac (9008345745418517492664163724023943551321608864799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec31f7a8bbb80dfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH4 = N3.frac (3311073432216002760952295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef862fc7e7b47168
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1496952413803052165521 : Int) * (3311073432216002760952295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4956519366634901960162311201151090399924820695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH4) = N3.frac (-4956519366634901960162311201151090399924820695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4956519366634901960162311201151090399924820695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008345745418517492664163724023943551321608864799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH4)) = N3.frac (9008345745418517492664163724023943551321608864799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008345745418517492664163724023943551321608864799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008345745418517492664163724023943551321608864799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH4)) = q11EdgeS005G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 3 2 q11EdgeS005G010082P02AtanH4 q11EdgeS005G010082P02AtanH3 q11EdgeS005G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34c561f537b51fd7 : q11EdgeS005G010082P02AtanH2 = N3.frac (19064215548763559293698410464620704132798991113805580855858589211079672117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanH2_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 2 4 = q11EdgeS005G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH2 = N3.frac (19064215548763559293698410464620704132798991113805580855858589211079672117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34c561f537b51fd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH3 = N3.frac (9008345745418517492664163724023943551321608864799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec31f7a8bbb80dfb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1496952413803052165521 : Int) * (9008345745418517492664163724023943551321608864799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13485064907976705014146557122242084279096591410146135010385587458395279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH3) = N3.frac (-13485064907976705014146557122242084279096591410146135010385587458395279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13485064907976705014146557122242084279096591410146135010385587458395279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19064215548763559293698410464620704132798991113805580855858589211079672117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH3)) = N3.frac (19064215548763559293698410464620704132798991113805580855858589211079672117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19064215548763559293698410464620704132798991113805580855858589211079672117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19064215548763559293698410464620704132798991113805580855858589211079672117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH3)) = q11EdgeS005G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 2 3 q11EdgeS005G010082P02AtanH3 q11EdgeS005G010082P02AtanH2 q11EdgeS005G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b6e4eace76904f62 : q11EdgeS005G010082P02AtanH1 = N3.frac (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanH1_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 1 5 = q11EdgeS005G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH1 = N3.frac (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6e4eace76904f62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH2 = N3.frac (19064215548763559293698410464620704132798991113805580855858589211079672117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34c561f537b51fd7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1496952413803052165521 : Int) * (19064215548763559293698410464620704132798991113805580855858589211079672117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28538223482983288831564106904094607954041706401512886051989727771973982136497465981019492477957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH2) = N3.frac (-28538223482983288831564106904094607954041706401512886051989727771973982136497465981019492477957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28538223482983288831564106904094607954041706401512886051989727771973982136497465981019492477957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH2)) = N3.frac (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH2)) = q11EdgeS005G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 1 4 q11EdgeS005G010082P02AtanH2 q11EdgeS005G010082P02AtanH1 q11EdgeS005G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3162433d6c5d2176 : q11EdgeS005G010082P02AtanH0 = N3.frac (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanH0_exact : hsum (-q11EdgeS005G010082P02AtanDown ^ 2) 0 6 = q11EdgeS005G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge8 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (-1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P02AtanH0 = N3.frac (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3162433d6c5d2176
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P02AtanH1 = N3.frac (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6e4eace76904f62
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1496952413803052165521 : Int) * (9608434536238310246974100231478064346601129087824791603357514401269681421287876890567891485692923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14383369271890548628843445683169342508702795480691229341869532377169689501645718296269552745545173258929838804374307883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH1) = N3.frac (-14383369271890548628843445683169342508702795480691229341869532377169689501645718296269552745545173258929838804374307883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14383369271890548628843445683169342508702795480691229341869532377169689501645718296269552745545173258929838804374307883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH1)) = N3.frac (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P02AtanDown ^ 2)) * q11EdgeS005G010082P02AtanH1)) = q11EdgeS005G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P02AtanDown ^ 2) 0 5 q11EdgeS005G010082P02AtanH1 q11EdgeS005G010082P02AtanH0 q11EdgeS005G010082P02AtanH1_exact hBridge33
theorem q11EdgeS005G010082P02AtanP0_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46a5b928d6745c0f : q11EdgeS005G010082P02AtanP1 = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP1_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP1 = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46a5b928d6745c0f
  have hBridge2 : q11EdgeS005G010082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP0 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1496952413803052165521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1496952413803052165521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP0 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 0 q11EdgeS005G010082P02AtanP0 q11EdgeS005G010082P02AtanP1 q11EdgeS005G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de2920510eef1870 : q11EdgeS005G010082P02AtanP2 = N3.frac (2240866529190784323527965484893967581201441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP2_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP2 = N3.frac (2240866529190784323527965484893967581201441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de2920510eef1870
  have hBridge2 : q11EdgeS005G010082P02AtanP1 = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46a5b928d6745c0f
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1496952413803052165521 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2240866529190784323527965484893967581201441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP1 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (2240866529190784323527965484893967581201441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2240866529190784323527965484893967581201441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2240866529190784323527965484893967581201441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP1 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 1 q11EdgeS005G010082P02AtanP1 q11EdgeS005G010082P02AtanP2 q11EdgeS005G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e825b17864d9f6c3 : q11EdgeS005G010082P02AtanP3 = N3.frac (3354470559882612249377947116358331573070716023180520605975715761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP3_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP3 = N3.frac (3354470559882612249377947116358331573070716023180520605975715761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e825b17864d9f6c3
  have hBridge2 : q11EdgeS005G010082P02AtanP2 = N3.frac (2240866529190784323527965484893967581201441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de2920510eef1870
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2240866529190784323527965484893967581201441 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3354470559882612249377947116358331573070716023180520605975715761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP2 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (3354470559882612249377947116358331573070716023180520605975715761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3354470559882612249377947116358331573070716023180520605975715761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3354470559882612249377947116358331573070716023180520605975715761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP2 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 2 q11EdgeS005G010082P02AtanP2 q11EdgeS005G010082P02AtanP3 q11EdgeS005G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8cd58e28b703eb68 : q11EdgeS005G010082P02AtanP4 = N3.frac (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP4_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP4 = N3.frac (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8cd58e28b703eb68
  have hBridge2 : q11EdgeS005G010082P02AtanP3 = N3.frac (3354470559882612249377947116358331573070716023180520605975715761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e825b17864d9f6c3
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3354470559882612249377947116358331573070716023180520605975715761 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP3 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP3 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 3 q11EdgeS005G010082P02AtanP3 q11EdgeS005G010082P02AtanP4 q11EdgeS005G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a261aa548281d7b : q11EdgeS005G010082P02AtanP5 = N3.frac (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP5_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP5 = N3.frac (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a261aa548281d7b
  have hBridge2 : q11EdgeS005G010082P02AtanP4 = N3.frac (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8cd58e28b703eb68
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5021482801647552250739848759236317537935269703702829205796720234364043008009020476481 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP4 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP4 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 4 q11EdgeS005G010082P02AtanP4 q11EdgeS005G010082P02AtanP5 q11EdgeS005G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_054e5110a9e867d3 : q11EdgeS005G010082P02AtanP6 = N3.frac (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanP6_exact : (q11EdgeS005G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P02AtanP6 = N3.frac (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_054e5110a9e867d3
  have hBridge2 : q11EdgeS005G010082P02AtanP5 = N3.frac (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a261aa548281d7b
  have hBridge3 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38690469289 : Int) * (-38690469289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1496952413803052165521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P02AtanDown ^ 2) = (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanDown) := pow_two q11EdgeS005G010082P02AtanDown
  have hBridge10 : (q11EdgeS005G010082P02AtanDown ^ 2) = N3.frac (1496952413803052165521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7516920800796816355278122576959494696159170769792254617226014968286640451600324905873065338993098299611601 : Int) * (1496952413803052165521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P02AtanP5 * (q11EdgeS005G010082P02AtanDown ^ 2)) = N3.frac (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P02AtanP5 * (q11EdgeS005G010082P02AtanDown ^ 2)) = q11EdgeS005G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P02AtanDown ^ 2) 5 q11EdgeS005G010082P02AtanP5 q11EdgeS005G010082P02AtanP6 q11EdgeS005G010082P02AtanP5_exact hBridge19
def q11EdgeS005G010082P02AtanSeries : QI := ⟨((-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401 : Rat) / (45045 * 2 ^ 507)), ((-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G010082P02AtanShifted : QI := ⟨((708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G010082P02AtanPositive : QI := ⟨((708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G010082P02AtanValue : QI := ⟨((54066547039 : Rat) / 137438953472), ((216266188157 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_832e085db9d1fe89 : q11EdgeS005G010082P02AtanSeries.lo = N3.frac (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4766dc7272df7c6f : q11EdgeS005G010082P02AtanSeries.hi = N3.frac (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanSeries_exact : atser q11EdgeS005G010082P02AtanRatio = q11EdgeS005G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P02AtanRatio q11EdgeS005G010082P02AtanDown q11EdgeS005G010082P02AtanUp q11EdgeS005G010082P02AtanH0 q11EdgeS005G010082P02AtanP6 q11EdgeS005G010082P02AtanSeries
    q11EdgeS005G010082P02AtanDown_exact q11EdgeS005G010082P02AtanUp_exact q11EdgeS005G010082P02AtanH0_exact q11EdgeS005G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02AtanDown = N3.frac (-38690469289) (549755813888) := by simp only [q11EdgeS005G010082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P02AtanUp = N3.frac (-77380938577) (1099511627776) := by simp only [q11EdgeS005G010082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P02AtanH0 = N3.frac (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3162433d6c5d2176
  have hBridge7 : q11EdgeS005G010082P02AtanP6 = N3.frac (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_054e5110a9e867d3
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-38690469289 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-38690469289 : Int) * (8723405524840549161486156486924678454905780185137726223742344012948361570545575706890958131937733719246347984326065208277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-337512653554336193954374839156007401815732059641655930694993103681851601688061403862289081275521696524760574912974679303052657105053 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) = N3.frac (-337512653554336193954374839156007401815732059641655930694993103681851601688061403862289081275521696524760574912974679303052657105053) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082P02AtanDown) = N3.frac (38690469289) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38690469289) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38690469289 : Int) * (11252472737119166092881183714117940622338775711572119065952189114807167169866262833142241336560937101574516630919532056263809121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) = N3.frac (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat)) = N3.frac (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-337512653554336193954374839156007401815732059641655930694993103681851601688061403862289081275521696524760574912974679303052657105053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) - (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat))) = N3.frac (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-337512653554336193954374839156007401815732059641655930694993103681851601688061403862289081275521696524760574912974679303052657105053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (435363450860818866049909560017047137372523949022440194629874538488766796542799688382892019800837249805529509253611902853125926878208584969 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1326090224317572362415685735802376448177332886642014749206747314496017633498084576624872274005514248604622711759034404406729841491285418575849643857382781231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) + (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat))) = N3.frac (-1326090224317572362415685735802376448177332886642014749206747314496017633498084576624872274005514248604622711759034404406729841491285418575849643857382781231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-77380938577 : Int) * 549755813888 - (-38690469289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082P02AtanUp - q11EdgeS005G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1326090224317572362415685735802376448177332886642014749206747314496017633498084576624872274005514248604622711759034404406729841491285418575849643857382781231 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) + (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P02AtanUp - q11EdgeS005G010082P02AtanDown)) = N3.frac (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082P02AtanSeries.lo = N3.frac (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_832e085db9d1fe89
  have hBridge53 : q11EdgeS005G010082P02AtanSeries.hi = N3.frac (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4766dc7272df7c6f
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) - (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat))) = q11EdgeS005G010082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082P02AtanDown * q11EdgeS005G010082P02AtanH0) + (((-q11EdgeS005G010082P02AtanDown) * q11EdgeS005G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P02AtanUp - q11EdgeS005G010082P02AtanDown)) = q11EdgeS005G010082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e0c6693801f3ad8a : q11EdgeS005G010082P02AtanShifted.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b355998497764be0 : q11EdgeS005G010082P02AtanShifted.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanShifted_exact : atanS q11EdgeS005G010082P02AtanReduced = q11EdgeS005G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P02AtanReduced q11EdgeS005G010082P02AtanRatio q11EdgeS005G010082P02AtanIndex q11EdgeS005G010082P02AtanSeries q11EdgeS005G010082P02AtanShifted
    q11EdgeS005G010082P02AtanIndex_exact q11EdgeS005G010082P02AtanRatio_exact q11EdgeS005G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P02AtanSeries.lo = N3.frac (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_832e085db9d1fe89
  have hBridge9 : q11EdgeS005G010082P02AtanSeries.hi = N3.frac (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4766dc7272df7c6f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1326090224317575379484400201277118174050583804778676740797714040006566418528636303778772315607354742046319931561175556726228969021772190738522909842876616401 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G010082P02AtanSeries.lo) = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1326090224300406937189979696976377418976156961807731838643228805525015347701414060270485513463727238300363068712050224217232312032261315296494963582526599471 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G010082P02AtanSeries.hi) = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P02AtanShifted.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0c6693801f3ad8a
  have hBridge21 : q11EdgeS005G010082P02AtanShifted.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b355998497764be0
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G010082P02AtanSeries.lo) = q11EdgeS005G010082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G010082P02AtanSeries.hi) = q11EdgeS005G010082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b67cf1b32cb66df1 : q11EdgeS005G010082P02AtanPositive.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96e5a4aea9e72b6e : q11EdgeS005G010082P02AtanPositive.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P02AtanPositive_exact : atanP q11EdgeS005G010082P02AtanMagnitude = q11EdgeS005G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P02AtanMagnitude q11EdgeS005G010082P02AtanReduced q11EdgeS005G010082P02AtanShifted q11EdgeS005G010082P02AtanPositive
    q11EdgeS005G010082P02AtanReduced_exact q11EdgeS005G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02AtanMagnitude = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5374067583625180918781 : Int) * 1 ≤ (1 : Int) * 12948984616150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P02AtanShifted.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0c6693801f3ad8a
  have hBridge10 : q11EdgeS005G010082P02AtanShifted.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b355998497764be0
  have hBridge11 : q11EdgeS005G010082P02AtanPositive.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b67cf1b32cb66df1
  have hBridge12 : q11EdgeS005G010082P02AtanPositive.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96e5a4aea9e72b6e
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P02AtanShifted.lo = q11EdgeS005G010082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P02AtanShifted.hi = q11EdgeS005G010082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P02AtanValue_exact : atanI q11EdgeS005G010082P02AtanArgument = q11EdgeS005G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P02AtanArgument q11EdgeS005G010082P02AtanMagnitude q11EdgeS005G010082P02AtanPositive q11EdgeS005G010082P02AtanValue
    q11EdgeS005G010082P02AtanMagnitude_exact q11EdgeS005G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02AtanArgument = N3.frac (5374067583625180918781) (12948984616150000000000) := by simp only [q11EdgeS005G010082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12948984616150000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12948984616150000000000 ≤ (5374067583625180918781 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P02AtanPositive.lo = N3.frac (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b67cf1b32cb66df1
  have hBridge10 : q11EdgeS005G010082P02AtanPositive.hi = N3.frac (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96e5a4aea9e72b6e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (432532376312 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1787966343168430699407355365580081875868080995432567696094293690763413886673280892128967099211485395778368546987892953099356930954088290019426677957303819473192404400472064 rfl
  have hInt13 : (708065239267123536794536604429181169070187534042837302602666872623307563477207839329868215321811043872690184213327101774379231724702132920854447555701285976060367665443839 : Int) * 1099511627776 < ((432532376312 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11958948978562837393720438785142780035222727272630710183475592389544449008464290057518512468450550985079825650363191903208881071173032369332886560072180526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P02AtanPositive.lo) = N3.frac (432532376312) 1099511627776 := root129_rdn_cert (432532376312 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((432532376314 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 357656541546380684443073314803955913408101226540338235359385440369301150721550353530692058455580852918074810238059893411710785056124473819281472098107032188236276399341567 rfl
  have hInt17 : (141613047853752169408645138439015479076619791575667329299570275245733601548664098718230432587326413946266564411800215308453478360118843717445922522566267729381292731148493 : Int) * 1099511627776 ≤ (432532376314 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2328516883018022917141846069089017772559518000701445896168416261290516414798682906605063880406336434614864289591335588802377348927790658470440805368167811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS005G010082P02AtanPositive.hi) = N3.frac (432532376314) 1099511627776 := root129_rup_cert (432532376314 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P02AtanValue.lo = N3.frac (54066547039) (137438953472) := by simp only [q11EdgeS005G010082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P02AtanValue.hi = N3.frac (216266188157) (549755813888) := by simp only [q11EdgeS005G010082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (432532376312 : Int) * 137438953472 = (54066547039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P02AtanPositive.lo) = q11EdgeS005G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (432532376314 : Int) * 549755813888 = (216266188157 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P02AtanPositive.hi) = q11EdgeS005G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P02 : EV := ⟨⟨((80474346737 : Rat) / 1099511627776), ((20118586687 : Rat) / 274877906944)⟩, ⟨((56986068643 : Rat) / 274877906944), ((455888549177 : Rat) / 2199023255552)⟩, ⟨((54066547039 : Rat) / 137438953472), ((216266188157 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082P02AtU_exact : edge q11EdgeS005G010082P02U q11EdgeS005G010082Y = q11EdgeS005G010082P02 := by
  refine q11Edge082_exact q11EdgeS005G010082P02U q11EdgeS005G010082Y q11EdgeS005G010082P02LogArgument q11EdgeS005G010082P02AtanArgument q11EdgeS005G010082P02LogValue q11EdgeS005G010082P02AtanValue q11EdgeS005G010082P02
    q11EdgeS005G010082P02LogArgument_exact q11EdgeS005G010082P02AtanArgument_exact q11EdgeS005G010082P02LogValue_exact q11EdgeS005G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P02U = N3.frac (5374067583625180918781) (11394851455513409845000) := by simp only [q11EdgeS005G010082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (5374067583625180918781 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P02LogValue.lo = N3.frac (56986068643) (137438953472) := by simp only [q11EdgeS005G010082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P02LogValue.hi = N3.frac (455888549177) (1099511627776) := by simp only [q11EdgeS005G010082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (56986068643 : Int) * (274877906944 : Int) = (56986068643 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) = N3.frac (56986068643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (455888549177 : Int) * (2199023255552 : Int) = (455888549177 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) = N3.frac (455888549177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P02AtanValue.lo = N3.frac (54066547039) (137438953472) := by simp only [q11EdgeS005G010082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P02AtanValue.hi = N3.frac (216266188157) (549755813888) := by simp only [q11EdgeS005G010082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((56986068643 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-217891838301 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-217891838301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5374067583625180918781 : Int) * (-217891838301 : Int) * (3132192918029318027118043463680000 : Int) = (-1170965464949903716146900266031081 : Int) * 11394851455513409845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1170965464949903716146900266031081) (3132192918029318027118043463680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2447025717210404708685971456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (54066547039 : Int) * (2447025717210404708685971456 : Int) = (1093917009150564584499765625 : Int) * 2278970291102681969 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.lo) = N3.frac (1093917009150564584499765625) (2447025717210404708685971456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2447025717210404708685971456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3132192918029318027118043463680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1170965464949903716146900266031081 : Int) * 2447025717210404708685971456 + (1093917009150564584499765625 : Int) * 3132192918029318027118043463680000) * (3132192918029318027118043463680000 : Int) = (229248306762818952012799733968919 : Int) * 3132192918029318027118043463680000 * 2447025717210404708685971456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.lo)) = N3.frac (229248306762818952012799733968919) (3132192918029318027118043463680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((455888549177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1743134706375 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1743134706375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (200460346753876353735554781675520 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5374067583625180918781 : Int) * (-1743134706375 : Int) * (200460346753876353735554781675520 : Int) = (-74941789755375083991324569263431 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-74941789755375083991324569263431) (200460346753876353735554781675520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (216266188157 : Int) * (9788102868841618834743885824 : Int) = (4375668036622491126461796875 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.hi) = N3.frac (4375668036622491126461796875) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (200460346753876353735554781675520 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (200460346753876353735554781675520 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-74941789755375083991324569263431 : Int) * 9788102868841618834743885824 + (4375668036622491126461796875 : Int) * 200460346753876353735554781675520) * (200460346753876353735554781675520 : Int) = (14671891634653534278613030736569 : Int) * 200460346753876353735554781675520 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.hi)) = N3.frac (14671891634653534278613030736569) (200460346753876353735554781675520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3132192918029318027118043463680000 : Nat) := by decide +kernel
  have hInt79 : (80474346737 : Int) * 3132192918029318027118043463680000 ≤ (229248306762818952012799733968919 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (229248306762818952012799733968919 : Int) * 1099511627776 < ((80474346737 : Int)+1) * 3132192918029318027118043463680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.lo))) = N3.frac (80474346737) 1099511627776 := root129_rdn_cert (80474346737 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (200460346753876353735554781675520 : Nat) := by decide +kernel
  have hInt83 : ((80474346748 : Int)-1) * 200460346753876353735554781675520 < (14671891634653534278613030736569 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (14671891634653534278613030736569 : Int) * 1099511627776 ≤ (80474346748 : Int) * 200460346753876353735554781675520 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.hi))) = N3.frac (80474346748) 1099511627776 := root129_rup_cert (80474346748 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P02.g.lo = N3.frac (80474346737) (1099511627776) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (80474346737 : Int) * 1099511627776 = (80474346737 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.lo))) = q11EdgeS005G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P02.g.hi = N3.frac (20118586687) (274877906944) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (80474346748 : Int) * 274877906944 = (20118586687 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P02AtanValue.hi))) = q11EdgeS005G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P02.l.lo = N3.frac (56986068643) (274877906944) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (56986068643 : Int) * 274877906944 = (56986068643 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.lo) = q11EdgeS005G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P02.l.hi = N3.frac (455888549177) (2199023255552) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (455888549177 : Int) * 2199023255552 = (455888549177 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P02LogValue.hi) = q11EdgeS005G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P02.a.lo = N3.frac (54066547039) (137438953472) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (54066547039 : Int) * 137438953472 = (54066547039 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P02AtanValue.lo = q11EdgeS005G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P02.a.hi = N3.frac (216266188157) (549755813888) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (216266188157 : Int) * 549755813888 = (216266188157 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P02AtanValue.hi = q11EdgeS005G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P02_exact : edge (q11EdgeS005G010082X - pinnedEdge 2) q11EdgeS005G010082Y = q11EdgeS005G010082P02 := by
  rw [q11EdgeS005G010082P02U_exact]
  exact q11EdgeS005G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
