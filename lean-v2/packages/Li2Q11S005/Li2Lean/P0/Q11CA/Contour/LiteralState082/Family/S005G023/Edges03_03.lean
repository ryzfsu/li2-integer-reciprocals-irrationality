/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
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

def q11EdgeS005G023082P03U : Rat := ((-3046611013667380896321 : Rat) / 8052581286980625511250)
def q11EdgeS005G023082P03LogArgument : Rat := ((53873609327418258951072793077120221351335041 : Rat) / 64844065383430547077893491328314323876562500)
def q11EdgeS005G023082P03AtanArgument : Rat := ((-1015537004555793632107 : Rat) / 2225902330362500000000)
theorem q11EdgeS005G023082P03U_exact : q11EdgeS005G023082X - pinnedEdge 3 = q11EdgeS005G023082P03U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (20 : Int) * 32210325147922502045000) * (8052581286980625511250 : Int) = (-3046611013667380896321 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 3) = N3.frac (-3046611013667380896321) (8052581286980625511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P03U = N3.frac (-3046611013667380896321) (8052581286980625511250) := by simp only [q11EdgeS005G023082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3046611013667380896321 : Int) * 8052581286980625511250 = (-3046611013667380896321 : Int) * 8052581286980625511250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 3) = q11EdgeS005G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P03LogArgument_exact : q11EdgeS005G023082P03U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P03LogArgument := by
  have hBridge1 : q11EdgeS005G023082P03U = N3.frac (-3046611013667380896321) (8052581286980625511250) := by simp only [q11EdgeS005G023082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3046611013667380896321 : Int) * (-3046611013667380896321 : Int) * (64844065383430547077893491328314323876562500 : Int) = (9281838668599386146640136827120221351335041 : Int) * 8052581286980625511250 * 8052581286980625511250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03U * q11EdgeS005G023082P03U) = N3.frac (9281838668599386146640136827120221351335041) (64844065383430547077893491328314323876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03U ^ 2) = (q11EdgeS005G023082P03U * q11EdgeS005G023082P03U) := pow_two q11EdgeS005G023082P03U
  have hBridge8 : (q11EdgeS005G023082P03U ^ 2) = N3.frac (9281838668599386146640136827120221351335041) (64844065383430547077893491328314323876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9281838668599386146640136827120221351335041 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 64844065383430547077893491328314323876562500) * (64844065383430547077893491328314323876562500 : Int) = (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P03U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P03LogArgument = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := by simp only [q11EdgeS005G023082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 = (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P03U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P03AtanArgument_exact : q11EdgeS005G023082P03U / q11EdgeS005G023082Y = q11EdgeS005G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P03U = N3.frac (-3046611013667380896321) (8052581286980625511250) := by simp only [q11EdgeS005G023082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3046611013667380896321 : Int) * 6442065029584500409 * (2225902330362500000000 : Int) = (-1015537004555793632107 : Int) * 8052581286980625511250 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03U / q11EdgeS005G023082Y) = N3.frac (-1015537004555793632107) (2225902330362500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P03AtanArgument = N3.frac (-1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1015537004555793632107 : Int) * 2225902330362500000000 = (-1015537004555793632107 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P03U / q11EdgeS005G023082Y) = q11EdgeS005G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P03LogK : Int := 0
def q11EdgeS005G023082P03LogDown : Rat := ((913493926321 : Rat) / 1099511627776)
def q11EdgeS005G023082P03LogUp : Rat := ((456746963161 : Rat) / 549755813888)
def q11EdgeS005G023082P03LogY : Rat := ((-186017701455 : Rat) / 2013005554097)
theorem q11EdgeS005G023082P03LogK_exact : logRed q11EdgeS005G023082P03LogArgument = q11EdgeS005G023082P03LogK := by
  have hBridge1 : q11EdgeS005G023082P03LogArgument = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := by simp only [q11EdgeS005G023082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (64844065383430547077893491328314323876562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10873669313302685700355419539256357652062439 : Int) * 53873609327418258951072793077120221351335041 + (9034038952932373456171379966270333989083514 : Int) * 64844065383430547077893491328314323876562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P03LogArgument.num = (53873609327418258951072793077120221351335041 : Int) ∧ q11EdgeS005G023082P03LogArgument.den = (64844065383430547077893491328314323876562500 : Nat) := N3.canonical hInt2 (-10873669313302685700355419539256357652062439) (9034038952932373456171379966270333989083514) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 53873609327418258951072793077120221351335041 := by decide +kernel
  have hInt6 : (53873609327418258951072793077120221351335041 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 53873609327418258951072793077120221351335041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 64844065383430547077893491328314323876562500 := by decide +kernel
  have hInt9 : (64844065383430547077893491328314323876562500 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 64844065383430547077893491328314323876562500 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53873609327418258951072793077120221351335041 : Int) * 1 * (64844065383430547077893491328314323876562500 : Int) = (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P03LogArgument / pow2z (0 : Int)) = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64844065383430547077893491328314323876562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (53873609327418258951072793077120221351335041 : Int) * 3 ≤ (4 : Int) * 64844065383430547077893491328314323876562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (64844065383430547077893491328314323876562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 64844065383430547077893491328314323876562500 ≤ (53873609327418258951072793077120221351335041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53873609327418258951072793077120221351335041 : Int) - (Nat.log2 64844065383430547077893491328314323876562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P03LogDown_exact : rdn (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK) = q11EdgeS005G023082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogArgument = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := by simp only [q11EdgeS005G023082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53873609327418258951072793077120221351335041 : Int) * 1 * (64844065383430547077893491328314323876562500 : Int) = (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK) = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64844065383430547077893491328314323876562500 : Nat) := by decide +kernel
  have hInt17 : (913493926321 : Int) * 64844065383430547077893491328314323876562500 ≤ (53873609327418258951072793077120221351335041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (53873609327418258951072793077120221351335041 : Int) * 1099511627776 < ((913493926321 : Int)+1) * 64844065383430547077893491328314323876562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK)) = N3.frac (913493926321) 1099511627776 := root129_rdn_cert (913493926321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P03LogDown = N3.frac (913493926321) (1099511627776) := by simp only [q11EdgeS005G023082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913493926321 : Int) * 1099511627776 = (913493926321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK)) = q11EdgeS005G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P03LogUp_exact : rup (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK) = q11EdgeS005G023082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogArgument = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := by simp only [q11EdgeS005G023082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64844065383430547077893491328314323876562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53873609327418258951072793077120221351335041 : Int) * 1 * (64844065383430547077893491328314323876562500 : Int) = (53873609327418258951072793077120221351335041 : Int) * 64844065383430547077893491328314323876562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK) = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64844065383430547077893491328314323876562500 : Nat) := by decide +kernel
  have hInt17 : ((913493926322 : Int)-1) * 64844065383430547077893491328314323876562500 < (53873609327418258951072793077120221351335041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (53873609327418258951072793077120221351335041 : Int) * 1099511627776 ≤ (913493926322 : Int) * 64844065383430547077893491328314323876562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK)) = N3.frac (913493926322) 1099511627776 := root129_rup_cert (913493926322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P03LogUp = N3.frac (456746963161) (549755813888) := by simp only [q11EdgeS005G023082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913493926322 : Int) * 549755813888 = (456746963161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P03LogArgument / pow2z q11EdgeS005G023082P03LogK)) = q11EdgeS005G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P03LogY_exact : logCoordinate q11EdgeS005G023082P03LogDown = q11EdgeS005G023082P03LogY := by
  have hBridge1 : q11EdgeS005G023082P03LogDown = N3.frac (913493926321) (1099511627776) := by simp only [q11EdgeS005G023082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((913493926321 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-186017701455 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P03LogDown - (1 : Rat)) = N3.frac (-186017701455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((913493926321 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2013005554097 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P03LogDown + (1 : Rat)) = N3.frac (2013005554097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-186017701455 : Int) * 1099511627776 * (2013005554097 : Int) = (-186017701455 : Int) * 1099511627776 * (2013005554097 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P03LogDown - (1 : Rat)) / (q11EdgeS005G023082P03LogDown + (1 : Rat))) = N3.frac (-186017701455) (2013005554097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P03LogDown = ((q11EdgeS005G023082P03LogDown - (1 : Rat)) / (q11EdgeS005G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P03LogDown = N3.frac (-186017701455) (2013005554097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-186017701455 : Int) * 2013005554097 = (-186017701455 : Int) * 2013005554097 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P03LogDown = q11EdgeS005G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P03LogH0 : Rat := ((84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748 : Rat) / 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773)
def q11EdgeS005G023082P03LogH1 : Rat := ((20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717 : Rat) / 62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991)
def q11EdgeS005G023082P03LogH2 : Rat := ((5154886216244168944716979474557657527776821126334541827111495333609265549408 : Rat) / 25617135676206685660009890718444048589675974854430753886133888826804965077665)
def q11EdgeS005G023082P03LogH3 : Rat := ((181830812763611828694575374476198736581739918390391 : Rat) / 1264359621505577821338799061136650975322691984090637)
def q11EdgeS005G023082P03LogH4 : Rat := ((44885528236370483510392724 : Rat) / 401166944721711629355055491)
def q11EdgeS005G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P03LogP1 : Rat := ((34602585254601509117025 : Rat) / 4052191360825369993485409)
def q11EdgeS005G023082P03LogP2 : Rat := ((1197338906301965785522193463916564195144850625 : Rat) / 16420254824747763913490896897878584095099895897281)
def q11EdgeS005G023082P03LogP3 : Rat := ((41431021583965099229632152891925700424285265357950992641419269390625 : Rat) / 66538014743393988727298417450504022310846687933586373730217893056636272929)
def q11EdgeS005G023082P03LogP4 : Rat := ((1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625 : Rat) / 269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961)
def q11EdgeS005G023082P03LogP5 : Rat := ((49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625 : Rat) / 1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049)
def q11EdgeS005G023082P03LogP6 : Rat := ((1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625 : Rat) / 4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041)
theorem q11EdgeS005G023082P03LogH6_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 6 0 = q11EdgeS005G023082P03LogH6 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P03LogH5_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 5 1 = q11EdgeS005G023082P03LogH5 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4052191360825369993485409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH6)) = q11EdgeS005G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 5 0 q11EdgeS005G023082P03LogH6 q11EdgeS005G023082P03LogH5 q11EdgeS005G023082P03LogH6_exact hBridge32
theorem q11EdgeS005G023082P03LogH4_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 4 2 = q11EdgeS005G023082P03LogH4 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH4 = N3.frac (44885528236370483510392724) (401166944721711629355055491) := by simp only [q11EdgeS005G023082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44574104969079069928339499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (1 : Int) * (44574104969079069928339499 : Int) = (34602585254601509117025 : Int) * 4052191360825369993485409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH5) = N3.frac (34602585254601509117025) (44574104969079069928339499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44574104969079069928339499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (401166944721711629355055491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44574104969079069928339499 + (34602585254601509117025 : Int) * 9) * (401166944721711629355055491 : Int) = (44885528236370483510392724 : Int) * 9 * 44574104969079069928339499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH5)) = N3.frac (44885528236370483510392724) (401166944721711629355055491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401166944721711629355055491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (401166944721711629355055491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44885528236370483510392724 : Int) * 401166944721711629355055491 = (44885528236370483510392724 : Int) * 401166944721711629355055491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH5)) = q11EdgeS005G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 4 1 q11EdgeS005G023082P03LogH5 q11EdgeS005G023082P03LogH4 q11EdgeS005G023082P03LogH5_exact hBridge32
theorem q11EdgeS005G023082P03LogH3_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 3 3 = q11EdgeS005G023082P03LogH3 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH3 = N3.frac (181830812763611828694575374476198736581739918390391) (1264359621505577821338799061136650975322691984090637) := by simp only [q11EdgeS005G023082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH4 = N3.frac (44885528236370483510392724) (401166944721711629355055491) := by simp only [q11EdgeS005G023082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (401166944721711629355055491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180622803072225403048399865876664425046098854870091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (44885528236370483510392724 : Int) * (180622803072225403048399865876664425046098854870091 : Int) = (172572813055203663739358371362044505091580502900 : Int) * 4052191360825369993485409 * 401166944721711629355055491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH4) = N3.frac (172572813055203663739358371362044505091580502900) (180622803072225403048399865876664425046098854870091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180622803072225403048399865876664425046098854870091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1264359621505577821338799061136650975322691984090637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180622803072225403048399865876664425046098854870091 + (172572813055203663739358371362044505091580502900 : Int) * 7) * (1264359621505577821338799061136650975322691984090637 : Int) = (181830812763611828694575374476198736581739918390391 : Int) * 7 * 180622803072225403048399865876664425046098854870091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH4)) = N3.frac (181830812763611828694575374476198736581739918390391) (1264359621505577821338799061136650975322691984090637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1264359621505577821338799061136650975322691984090637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1264359621505577821338799061136650975322691984090637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181830812763611828694575374476198736581739918390391 : Int) * 1264359621505577821338799061136650975322691984090637 = (181830812763611828694575374476198736581739918390391 : Int) * 1264359621505577821338799061136650975322691984090637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH4)) = q11EdgeS005G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 3 2 q11EdgeS005G023082P03LogH4 q11EdgeS005G023082P03LogH3 q11EdgeS005G023082P03LogH4_exact hBridge32
theorem q11EdgeS005G023082P03LogH2_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 2 4 = q11EdgeS005G023082P03LogH2 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH2 = N3.frac (5154886216244168944716979474557657527776821126334541827111495333609265549408) (25617135676206685660009890718444048589675974854430753886133888826804965077665) := by simp only [q11EdgeS005G023082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH3 = N3.frac (181830812763611828694575374476198736581739918390391) (1264359621505577821338799061136650975322691984090637) := by simp only [q11EdgeS005G023082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1264359621505577821338799061136650975322691984090637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5123427135241337132001978143688809717935194970886150777226777765360993015533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (181830812763611828694575374476198736581739918390391 : Int) * (5123427135241337132001978143688809717935194970886150777226777765360993015533 : Int) = (6291816200566362543000266173769561968325231089678209976943513649654506775 : Int) * 4052191360825369993485409 * 1264359621505577821338799061136650975322691984090637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH3) = N3.frac (6291816200566362543000266173769561968325231089678209976943513649654506775) (5123427135241337132001978143688809717935194970886150777226777765360993015533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5123427135241337132001978143688809717935194970886150777226777765360993015533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25617135676206685660009890718444048589675974854430753886133888826804965077665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5123427135241337132001978143688809717935194970886150777226777765360993015533 + (6291816200566362543000266173769561968325231089678209976943513649654506775 : Int) * 5) * (25617135676206685660009890718444048589675974854430753886133888826804965077665 : Int) = (5154886216244168944716979474557657527776821126334541827111495333609265549408 : Int) * 5 * 5123427135241337132001978143688809717935194970886150777226777765360993015533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH3)) = N3.frac (5154886216244168944716979474557657527776821126334541827111495333609265549408) (25617135676206685660009890718444048589675974854430753886133888826804965077665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25617135676206685660009890718444048589675974854430753886133888826804965077665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25617135676206685660009890718444048589675974854430753886133888826804965077665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5154886216244168944716979474557657527776821126334541827111495333609265549408 : Int) * 25617135676206685660009890718444048589675974854430753886133888826804965077665 = (5154886216244168944716979474557657527776821126334541827111495333609265549408 : Int) * 25617135676206685660009890718444048589675974854430753886133888826804965077665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH3)) = q11EdgeS005G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 2 3 q11EdgeS005G023082P03LogH3 q11EdgeS005G023082P03LogH2 q11EdgeS005G023082P03LogH3_exact hBridge32
theorem q11EdgeS005G023082P03LogH1_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 1 5 = q11EdgeS005G023082P03LogH1 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH1 = N3.frac (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717) (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991) := by simp only [q11EdgeS005G023082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH2 = N3.frac (5154886216244168944716979474557657527776821126334541827111495333609265549408) (25617135676206685660009890718444048589675974854430753886133888826804965077665) := by simp only [q11EdgeS005G023082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25617135676206685660009890718444048589675974854430753886133888826804965077665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (5154886216244168944716979474557657527776821126334541827111495333609265549408 : Int) * (20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997 : Int) = (35674477955071809329249173688698220981139710228216933636923460414764309692412437271323031518294240 : Int) * 4052191360825369993485409 * 25617135676206685660009890718444048589675974854430753886133888826804965077665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH2) = N3.frac (35674477955071809329249173688698220981139710228216933636923460414764309692412437271323031518294240) (20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997 + (35674477955071809329249173688698220981139710228216933636923460414764309692412437271323031518294240 : Int) * 3) * (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 : Int) = (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717 : Int) * 3 * 20761107175243220862382705461006108260051568180760657007082776147855408864794599810889635359945857997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH2)) = N3.frac (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717) (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717 : Int) * 62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 = (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717 : Int) * 62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH2)) = q11EdgeS005G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 1 4 q11EdgeS005G023082P03LogH2 q11EdgeS005G023082P03LogH1 q11EdgeS005G023082P03LogH2_exact hBridge32
theorem q11EdgeS005G023082P03LogH0_exact : hsum (q11EdgeS005G023082P03LogY ^ 2) 0 6 = q11EdgeS005G023082P03LogH0 := by
  have hBridge1 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge8 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P03LogH0 = N3.frac (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748) (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773) := by simp only [q11EdgeS005G023082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P03LogH1 = N3.frac (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717) (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991) := by simp only [q11EdgeS005G023082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34602585254601509117025 : Int) * (20868130609108436290370452982072202922994987311445307807993546529099701793871837122703604454500740717 : Int) * (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) = (240697089501944662161606096496750377636639191464647284090192367410384586532681331294058729804549368787451061484630378468975 : Int) * 4052191360825369993485409 * 62283321525729662587148116383018324780154704542281971021248328443566226594383799432668906079837573991 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH1) = N3.frac (240697089501944662161606096496750377636639191464647284090192367410384586532681331294058729804549368787451061484630378468975) (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 + (240697089501944662161606096496750377636639191464647284090192367410384586532681331294058729804549368787451061484630378468975 : Int) * 1) * (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) = (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748 : Int) * 1 * 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH1)) = N3.frac (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748) (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748 : Int) * 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 = (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748 : Int) * 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P03LogY ^ 2) * q11EdgeS005G023082P03LogH1)) = q11EdgeS005G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 0 5 q11EdgeS005G023082P03LogH1 q11EdgeS005G023082P03LogH0 q11EdgeS005G023082P03LogH1_exact hBridge32
theorem q11EdgeS005G023082P03LogP0_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P03LogP0 := by
  have hBridge1 : q11EdgeS005G023082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P03LogP1_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P03LogP1 := by
  have hBridge1 : q11EdgeS005G023082P03LogP1 = N3.frac (34602585254601509117025) (4052191360825369993485409) := by simp only [q11EdgeS005G023082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34602585254601509117025 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 1 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP0 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34602585254601509117025 : Int) * 4052191360825369993485409 = (34602585254601509117025 : Int) * 4052191360825369993485409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP0 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 0 q11EdgeS005G023082P03LogP0 q11EdgeS005G023082P03LogP1 q11EdgeS005G023082P03LogP0_exact hBridge19
theorem q11EdgeS005G023082P03LogP2_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P03LogP2 := by
  have hBridge1 : q11EdgeS005G023082P03LogP2 = N3.frac (1197338906301965785522193463916564195144850625) (16420254824747763913490896897878584095099895897281) := by simp only [q11EdgeS005G023082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP1 = N3.frac (34602585254601509117025) (4052191360825369993485409) := by simp only [q11EdgeS005G023082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16420254824747763913490896897878584095099895897281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34602585254601509117025 : Int) * (34602585254601509117025 : Int) * (16420254824747763913490896897878584095099895897281 : Int) = (1197338906301965785522193463916564195144850625 : Int) * 4052191360825369993485409 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP1 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (1197338906301965785522193463916564195144850625) (16420254824747763913490896897878584095099895897281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16420254824747763913490896897878584095099895897281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16420254824747763913490896897878584095099895897281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1197338906301965785522193463916564195144850625 : Int) * 16420254824747763913490896897878584095099895897281 = (1197338906301965785522193463916564195144850625 : Int) * 16420254824747763913490896897878584095099895897281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP1 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 1 q11EdgeS005G023082P03LogP1 q11EdgeS005G023082P03LogP2 q11EdgeS005G023082P03LogP1_exact hBridge19
theorem q11EdgeS005G023082P03LogP3_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P03LogP3 := by
  have hBridge1 : q11EdgeS005G023082P03LogP3 = N3.frac (41431021583965099229632152891925700424285265357950992641419269390625) (66538014743393988727298417450504022310846687933586373730217893056636272929) := by simp only [q11EdgeS005G023082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP2 = N3.frac (1197338906301965785522193463916564195144850625) (16420254824747763913490896897878584095099895897281) := by simp only [q11EdgeS005G023082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (16420254824747763913490896897878584095099895897281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66538014743393988727298417450504022310846687933586373730217893056636272929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1197338906301965785522193463916564195144850625 : Int) * (34602585254601509117025 : Int) * (66538014743393988727298417450504022310846687933586373730217893056636272929 : Int) = (41431021583965099229632152891925700424285265357950992641419269390625 : Int) * 16420254824747763913490896897878584095099895897281 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP2 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (41431021583965099229632152891925700424285265357950992641419269390625) (66538014743393988727298417450504022310846687933586373730217893056636272929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66538014743393988727298417450504022310846687933586373730217893056636272929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66538014743393988727298417450504022310846687933586373730217893056636272929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41431021583965099229632152891925700424285265357950992641419269390625 : Int) * 66538014743393988727298417450504022310846687933586373730217893056636272929 = (41431021583965099229632152891925700424285265357950992641419269390625 : Int) * 66538014743393988727298417450504022310846687933586373730217893056636272929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP2 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 2 q11EdgeS005G023082P03LogP2 q11EdgeS005G023082P03LogP3 q11EdgeS005G023082P03LogP2_exact hBridge19
theorem q11EdgeS005G023082P03LogP4_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P03LogP4 := by
  have hBridge1 : q11EdgeS005G023082P03LogP4 = N3.frac (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625) (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961) := by simp only [q11EdgeS005G023082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP3 = N3.frac (41431021583965099229632152891925700424285265357950992641419269390625) (66538014743393988727298417450504022310846687933586373730217893056636272929) := by simp only [q11EdgeS005G023082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (66538014743393988727298417450504022310846687933586373730217893056636272929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41431021583965099229632152891925700424285265357950992641419269390625 : Int) * (34602585254601509117025 : Int) * (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 : Int) = (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625 : Int) * 66538014743393988727298417450504022310846687933586373730217893056636272929 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP3 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625) (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625 : Int) * 269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 = (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625 : Int) * 269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP3 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 3 q11EdgeS005G023082P03LogP3 q11EdgeS005G023082P03LogP4 q11EdgeS005G023082P03LogP3_exact hBridge19
theorem q11EdgeS005G023082P03LogP5_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P03LogP5 := by
  have hBridge1 : q11EdgeS005G023082P03LogP5 = N3.frac (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625) (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049) := by simp only [q11EdgeS005G023082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP4 = N3.frac (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625) (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961) := by simp only [q11EdgeS005G023082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1433620456544387602664330857238454241166566894878628547460815842794456568017725453562890625 : Int) * (34602585254601509117025 : Int) * (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 : Int) = (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625 : Int) * 269624768509652218991983187805274133247422963386502039053023066855265050192137659881683576103192961 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP4 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625) (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625 : Int) * 1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 = (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625 : Int) * 1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP4 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 4 q11EdgeS005G023082P03LogP4 q11EdgeS005G023082P03LogP5 q11EdgeS005G023082P03LogP4_exact hBridge19
theorem q11EdgeS005G023082P03LogP6_exact : (q11EdgeS005G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P03LogP6 := by
  have hBridge1 : q11EdgeS005G023082P03LogP6 = N3.frac (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625) (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041) := by simp only [q11EdgeS005G023082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P03LogP5 = N3.frac (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625) (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049) := by simp only [q11EdgeS005G023082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge10 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge9.trans hBridge8
  have hInt11 : (1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49606974070317910031378178002054494078543971335011768355000105276815158636819019568868794794361325730150400390625 : Int) * (34602585254601509117025 : Int) * (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 : Int) = (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625 : Int) * 1092571157619352991832458744569138609920332438431256773576897430893765350492404085652553471079557888359032444490894065006049 * 4052191360825369993485409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P03LogP5 * (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625) (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625 : Int) * 4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 = (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625 : Int) * 4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P03LogP5 * (q11EdgeS005G023082P03LogY ^ 2)) = q11EdgeS005G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03LogY ^ 2) 5 q11EdgeS005G023082P03LogP5 q11EdgeS005G023082P03LogP6 q11EdgeS005G023082P03LogP5_exact hBridge19
def q11EdgeS005G023082P03LogPositive : QI := ⟨((-203788607119 : Rat) / 1099511627776), ((-50947151779 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P03LogPositive_exact : logPos q11EdgeS005G023082P03LogArgument q11EdgeS005G023082P03LogK = q11EdgeS005G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P03LogArgument q11EdgeS005G023082P03LogK q11EdgeS005G023082P03LogDown q11EdgeS005G023082P03LogUp q11EdgeS005G023082P03LogY q11EdgeS005G023082P03LogH0 q11EdgeS005G023082P03LogP6 q11EdgeS005G023082P03LogPositive
    q11EdgeS005G023082P03LogDown_exact q11EdgeS005G023082P03LogUp_exact q11EdgeS005G023082P03LogY_exact q11EdgeS005G023082P03LogH0_exact q11EdgeS005G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03LogDown = N3.frac (913493926321) (1099511627776) := by simp only [q11EdgeS005G023082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P03LogUp = N3.frac (456746963161) (549755813888) := by simp only [q11EdgeS005G023082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P03LogY = N3.frac (-186017701455) (2013005554097) := by simp only [q11EdgeS005G023082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P03LogH0 = N3.frac (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748) (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773) := by simp only [q11EdgeS005G023082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P03LogP6 = N3.frac (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625) (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041) := by simp only [q11EdgeS005G023082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (913493926321 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2013005554097 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-186017701455 : Int) * 1 < (0 : Int) * 2013005554097 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P03LogY) = N3.frac (186017701455) (2013005554097) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-186017701455) (2013005554097))
  have hInt18 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-186017701455 : Int) * (84368676226192125033260929428320423341502236950671418849511294546230316574447795926540676002930506772432949287283473383934748 : Int) * (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) = (-15694067226397362765909163515513132331218776624304665553349651561551240724215768384146008579627009713906287984527052179888212546664658340 : Int) * 2013005554097 * 84127979136690180371099323331823672963865597759206771565421102178819931987915114595246617273125957403645498225798843005465773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0) = N3.frac (-15694067226397362765909163515513132331218776624304665553349651561551240724215768384146008579627009713906287984527052179888212546664658340) (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15694067226397362765909163515513132331218776624304665553349651561551240724215768384146008579627009713906287984527052179888212546664658340 : Int) * (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) = (-31388134452794725531818327031026264662437553248609331106699303123102481448431536768292017159254019427812575969054104359776425093329316680 : Int) * 1 * 169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) = N3.frac (-31388134452794725531818327031026264662437553248609331106699303123102481448431536768292017159254019427812575969054104359776425093329316680) (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8912194397956910827223018133679525668134162979342091110991243611744119415176333186615322836332594048570370017640372788325576302185132661177964112444425922900977 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (186017701455 : Int) * (1716529549490981919915184215755295696400525017676594984792550319271171746398903677276245107327715636992825225247587645603165058837890625 : Int) * (8912194397956910827223018133679525668134162979342091110991243611744119415176333186615322836332594048570370017640372788325576302185132661177964112444425922900977 : Int) = (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 2013005554097 * 4427307405992115811540271040881648445351802084567406170598278047868757367836384877622246989191981181497896574126927034119481808382304605288178239041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) = N3.frac (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375) (8912194397956910827223018133679525668134162979342091110991243611744119415176333186615322836332594048570370017640372788325576302185132661177964112444425922900977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2013005554097 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-186017701455 : Int) * (-186017701455 : Int) * (4052191360825369993485409 : Int) = (34602585254601509117025 : Int) * 2013005554097 * 2013005554097 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) = N3.frac (34602585254601509117025) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P03LogY ^ 2) = (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogY) := pow_two q11EdgeS005G023082P03LogY
  have hBridge39 : (q11EdgeS005G023082P03LogY ^ 2) = N3.frac (34602585254601509117025) (4052191360825369993485409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4052191360825369993485409 - (34602585254601509117025 : Int) * 1) * (4052191360825369993485409 : Int) = (4017588775570768484368384 : Int) * 1 * 4052191360825369993485409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2)) = N3.frac (4017588775570768484368384) (4052191360825369993485409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8912194397956910827223018133679525668134162979342091110991243611744119415176333186615322836332594048570370017640372788325576302185132661177964112444425922900977 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4052191360825369993485409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8836091139497252932250984007483568645378544512488932282160512589923418781654111836238047168733332558347585673352873292457584700340687172329859133682276370481152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4017588775570768484368384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 4052191360825369993485409 * (8836091139497252932250984007483568645378544512488932282160512589923418781654111836238047168733332558347585673352873292457584700340687172329859133682276370481152 : Int) = (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 8912194397956910827223018133679525668134162979342091110991243611744119415176333186615322836332594048570370017640372788325576302185132661177964112444425922900977 * (4017588775570768484368384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))) = N3.frac (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375) (8836091139497252932250984007483568645378544512488932282160512589923418781654111836238047168733332558347585673352873292457584700340687172329859133682276370481152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8836091139497252932250984007483568645378544512488932282160512589923418781654111836238047168733332558347585673352873292457584700340687172329859133682276370481152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * (4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 : Int) = (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 1 * 8836091139497252932250984007483568645378544512488932282160512589923418781654111836238047168733332558347585673352873292457584700340687172329859133682276370481152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2)))) = N3.frac (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375) (4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((456746963161 : Int) * 1099511627776 - (913493926321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (913493926321 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (913493926321 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (913493926321 : Int) = (1 : Int) * 1099511627776 * (913493926321 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) / q11EdgeS005G023082P03LogDown) = N3.frac (1) (913493926321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31388134452794725531818327031026264662437553248609331106699303123102481448431536768292017159254019427812575969054104359776425093329316680 : Int) * 4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 - (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981) * (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) = (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435 : Int) * 169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 * 4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) = N3.frac (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435) (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435 : Int) * 1 + (0 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) * (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) = (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogK : Rat) * L2.lo)) = N3.frac (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435) (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31388134452794725531818327031026264662437553248609331106699303123102481448431536768292017159254019427812575969054104359776425093329316680 : Int) * 4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 + (319304881275899121993585456367696902188279180843423443622090890398249759109662235578874229938291440209266516727098887118755901317994247523193359375 : Int) * 169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981) * (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) = (-63052308331802520826447714565796778965468048688850235757234489478670836981291468904023636510887243169770560412114027057413751890581654786558153530830984169250685 : Int) * 169350089257113872240543666448599472988127985876308148778245009876611871168920919963605668686253809070599025643783830384679141177433421981 * 4418045569748626466125492003741784322689272256244466141080256294961709390827055918119023584366666279173792836676436646228792350170343586164929566841138185240576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) = N3.frac (-63052308331802520826447714565796778965468048688850235757234489478670836981291468904023636510887243169770560412114027057413751890581654786558153530830984169250685) (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (913493926321 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63052308331802520826447714565796778965468048688850235757234489478670836981291468904023636510887243169770560412114027057413751890581654786558153530830984169250685 : Int) * 913493926321 + (1 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) * (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) = (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 * 913493926321 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) / q11EdgeS005G023082P03LogDown)) = N3.frac (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173) (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173 : Int) * 1 + (0 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) * (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Int) = (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) / q11EdgeS005G023082P03LogDown)) + ((q11EdgeS005G023082P03LogK : Rat) * L2.hi)) = N3.frac (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173) (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Nat) := by decide +kernel
  have hInt114 : (-203788607119 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 ≤ (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-63052308331851693778164203030583791125748674011787230751084376688988638978412799366926524495166389801181057293906254100989725119197943195361124644949555946594435 : Int) * 1099511627776 < ((-203788607119 : Int)+1) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogK : Rat) * L2.lo))) = N3.frac (-203788607119) 1099511627776 := root129_rdn_cert (-203788607119 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 : Nat) := by decide +kernel
  have hInt118 : ((-203788607116 : Int)-1) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 < (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-63052308331430116041841514237286797631627835081688971068286729657757754268359503473262225621746036202859752658020637760635759239217401085023206468750593752162173 : Int) * 1099511627776 ≤ (-203788607116 : Int) * 340189508870644237891662884288117392847073963730823892863179734712051623093683305695164815996233303496382048424085621759617010963116456134699576646767640263524352 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) / q11EdgeS005G023082P03LogDown)) + ((q11EdgeS005G023082P03LogK : Rat) * L2.hi))) = N3.frac (-203788607116) 1099511627776 := root129_rup_cert (-203788607116 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P03LogPositive.lo = N3.frac (-203788607119) (1099511627776) := by simp only [q11EdgeS005G023082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P03LogPositive.hi = N3.frac (-50947151779) (274877906944) := by simp only [q11EdgeS005G023082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-203788607119 : Int) * 1099511627776 = (-203788607119 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogK : Rat) * L2.lo))) = q11EdgeS005G023082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-203788607116 : Int) * 274877906944 = (-50947151779 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P03LogY * q11EdgeS005G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P03LogY) * q11EdgeS005G023082P03LogP6) / ((1 : Rat) - (q11EdgeS005G023082P03LogY ^ 2))))) + ((q11EdgeS005G023082P03LogUp - q11EdgeS005G023082P03LogDown) / q11EdgeS005G023082P03LogDown)) + ((q11EdgeS005G023082P03LogK : Rat) * L2.hi))) = q11EdgeS005G023082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P03LogValue : QI := ⟨((-203788607119 : Rat) / 1099511627776), ((-50947151779 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P03LogValue_exact : logI q11EdgeS005G023082P03LogArgument = q11EdgeS005G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P03LogArgument q11EdgeS005G023082P03LogK q11EdgeS005G023082P03LogPositive q11EdgeS005G023082P03LogValue q11EdgeS005G023082P03LogK_exact q11EdgeS005G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03LogArgument = N3.frac (53873609327418258951072793077120221351335041) (64844065383430547077893491328314323876562500) := by simp only [q11EdgeS005G023082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64844065383430547077893491328314323876562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64844065383430547077893491328314323876562500 < (53873609327418258951072793077120221351335041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P03LogPositive.lo = N3.frac (-203788607119) (1099511627776) := by simp only [q11EdgeS005G023082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P03LogPositive.hi = N3.frac (-50947151779) (274877906944) := by simp only [q11EdgeS005G023082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P03LogValue.lo = N3.frac (-203788607119) (1099511627776) := by simp only [q11EdgeS005G023082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P03LogValue.hi = N3.frac (-50947151779) (274877906944) := by simp only [q11EdgeS005G023082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-203788607119 : Int) * 1099511627776 = (-203788607119 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P03LogPositive.lo = q11EdgeS005G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-50947151779 : Int) * 274877906944 = (-50947151779 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P03LogPositive.hi = q11EdgeS005G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P03AtanMagnitude : Rat := ((1015537004555793632107 : Rat) / 2225902330362500000000)
def q11EdgeS005G023082P03AtanReduced : Rat := ((1015537004555793632107 : Rat) / 2225902330362500000000)
def q11EdgeS005G023082P03AtanRatio : Rat := ((-194828321250912735786 : Rat) / 5467341665280793632107)
def q11EdgeS005G023082P03AtanDown : Rat := ((-39181016617 : Rat) / 1099511627776)
def q11EdgeS005G023082P03AtanUp : Rat := ((-4897627077 : Rat) / 137438953472)
def q11EdgeS005G023082P03AtanIndex : Nat := 2
theorem q11EdgeS005G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P03AtanArgument = q11EdgeS005G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P03AtanArgument = N3.frac (-1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1015537004555793632107 : Int) * 1 < (0 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P03AtanArgument) = N3.frac (1015537004555793632107) (2225902330362500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1015537004555793632107) (2225902330362500000000))
  have hBridge8 : q11EdgeS005G023082P03AtanMagnitude = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1015537004555793632107 : Int) * 2225902330362500000000 = (1015537004555793632107 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P03AtanArgument) = q11EdgeS005G023082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P03AtanMagnitude = q11EdgeS005G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P03AtanMagnitude = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1015537004555793632107 : Int) * 1 ≤ (1 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P03AtanReduced = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1015537004555793632107 : Int) * 2225902330362500000000 = (1015537004555793632107 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P03AtanMagnitude = q11EdgeS005G023082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P03AtanIndex_exact : atIdx q11EdgeS005G023082P03AtanReduced = q11EdgeS005G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P03AtanReduced = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2225902330362500000000 ≤ (1015537004555793632107 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2225902330362500000000 ≤ (1015537004555793632107 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1015537004555793632107 : Int) * 8 < (5 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G023082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G023082P03AtanIndex]
theorem q11EdgeS005G023082P03AtanRatio_exact : (q11EdgeS005G023082P03AtanReduced - (q11EdgeS005G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P03AtanReduced * ((q11EdgeS005G023082P03AtanIndex : Rat) / 4)) = q11EdgeS005G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P03AtanReduced = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G023082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1015537004555793632107 : Int) * 2 - (1 : Int) * 2225902330362500000000) * (2225902330362500000000 : Int) = (-97414160625456367893 : Int) * 2225902330362500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P03AtanReduced - ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-97414160625456367893) (2225902330362500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4451804660725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1015537004555793632107 : Int) * (1 : Int) * (4451804660725000000000 : Int) = (1015537004555793632107 : Int) * 2225902330362500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P03AtanReduced * ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1015537004555793632107) (4451804660725000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4451804660725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4451804660725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4451804660725000000000 + (1015537004555793632107 : Int) * 1) * (4451804660725000000000 : Int) = (5467341665280793632107 : Int) * 1 * 4451804660725000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P03AtanReduced * ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5467341665280793632107) (4451804660725000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225902330362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4451804660725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5467341665280793632107 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5467341665280793632107 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-97414160625456367893 : Int) * 4451804660725000000000 * (5467341665280793632107 : Int) = (-194828321250912735786 : Int) * 2225902330362500000000 * (5467341665280793632107 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P03AtanReduced - ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P03AtanReduced * ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-194828321250912735786) (5467341665280793632107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P03AtanRatio = N3.frac (-194828321250912735786) (5467341665280793632107) := by simp only [q11EdgeS005G023082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5467341665280793632107 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5467341665280793632107 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-194828321250912735786 : Int) * 5467341665280793632107 = (-194828321250912735786 : Int) * 5467341665280793632107 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P03AtanReduced - ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P03AtanReduced * ((q11EdgeS005G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P03AtanDown_exact : rdn q11EdgeS005G023082P03AtanRatio = q11EdgeS005G023082P03AtanDown := by
  have hBridge1 : q11EdgeS005G023082P03AtanRatio = N3.frac (-194828321250912735786) (5467341665280793632107) := by simp only [q11EdgeS005G023082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5467341665280793632107 : Nat) := by decide +kernel
  have hInt3 : (-39181016617 : Int) * 5467341665280793632107 ≤ (-194828321250912735786 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-194828321250912735786 : Int) * 1099511627776 < ((-39181016617 : Int)+1) * 5467341665280793632107 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P03AtanRatio) = N3.frac (-39181016617) 1099511627776 := root129_rdn_cert (-39181016617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-39181016617 : Int) * 1099511627776 = (-39181016617 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P03AtanRatio) = q11EdgeS005G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P03AtanUp_exact : rup q11EdgeS005G023082P03AtanRatio = q11EdgeS005G023082P03AtanUp := by
  have hBridge1 : q11EdgeS005G023082P03AtanRatio = N3.frac (-194828321250912735786) (5467341665280793632107) := by simp only [q11EdgeS005G023082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5467341665280793632107 : Nat) := by decide +kernel
  have hInt3 : ((-39181016616 : Int)-1) * 5467341665280793632107 < (-194828321250912735786 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-194828321250912735786 : Int) * 1099511627776 ≤ (-39181016616 : Int) * 5467341665280793632107 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P03AtanRatio) = N3.frac (-39181016616) 1099511627776 := root129_rup_cert (-39181016616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P03AtanUp = N3.frac (-4897627077) (137438953472) := by simp only [q11EdgeS005G023082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-39181016616 : Int) * 137438953472 = (-4897627077 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P03AtanRatio) = q11EdgeS005G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P03AtanH0 : Rat := ((8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G023082P03AtanH1 : Rat := ((2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G023082P03AtanH2 : Rat := ((1223315516151409873171521561966193066556445368415607955340989237326844917813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082P03AtanH3 : Rat := ((144545907424951550906290037448395230044373609394719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082P03AtanH4 : Rat := ((13284367647192646250645735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P03AtanP1 : Rat := ((1535152063141630124689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082P03AtanP2 : Rat := ((2356691856968003525218590259033421687346721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082P03AtanP3 : Rat := ((3617880366413510098286520654866962183646964061632655868805294769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082P03AtanP4 : Rat := ((5553996508699296785860915391365608552365403531678798041970840541566579970596869451841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082P03AtanP5 : Rat := ((8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082P03AtanP6 : Rat := ((13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082P03AtanH6_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 6 0 = q11EdgeS005G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P03AtanH5_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 5 1 = q11EdgeS005G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1535152063141630124689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH6)) = q11EdgeS005G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 5 0 q11EdgeS005G023082P03AtanH6 q11EdgeS005G023082P03AtanH5 q11EdgeS005G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_442c0d5a725f4db4 : q11EdgeS005G023082P03AtanH4 = N3.frac (13284367647192646250645735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanH4_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 4 2 = q11EdgeS005G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH4 = N3.frac (13284367647192646250645735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_442c0d5a725f4db4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1535152063141630124689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1535152063141630124689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH5) = N3.frac (-1535152063141630124689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1535152063141630124689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284367647192646250645735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH5)) = N3.frac (13284367647192646250645735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284367647192646250645735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284367647192646250645735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH5)) = q11EdgeS005G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 4 1 q11EdgeS005G023082P03AtanH5 q11EdgeS005G023082P03AtanH4 q11EdgeS005G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff67bf6fed74fdc0 : q11EdgeS005G023082P03AtanH3 = N3.frac (144545907424951550906290037448395230044373609394719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanH3_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 3 3 = q11EdgeS005G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH3 = N3.frac (144545907424951550906290037448395230044373609394719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff67bf6fed74fdc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH4 = N3.frac (13284367647192646250645735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_442c0d5a725f4db4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1535152063141630124689 : Int) * (13284367647192646250645735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20393524401119713696394427216684128794816051415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH4) = N3.frac (-20393524401119713696394427216684128794816051415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20393524401119713696394427216684128794816051415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144545907424951550906290037448395230044373609394719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH4)) = N3.frac (144545907424951550906290037448395230044373609394719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144545907424951550906290037448395230044373609394719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144545907424951550906290037448395230044373609394719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH4)) = q11EdgeS005G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 3 2 q11EdgeS005G023082P03AtanH4 q11EdgeS005G023082P03AtanH3 q11EdgeS005G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2475aaa8e53caf1 : q11EdgeS005G023082P03AtanH2 = N3.frac (1223315516151409873171521561966193066556445368415607955340989237326844917813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanH2_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 2 4 = q11EdgeS005G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH2 = N3.frac (1223315516151409873171521561966193066556445368415607955340989237326844917813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2475aaa8e53caf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH3 = N3.frac (144545907424951550906290037448395230044373609394719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff67bf6fed74fdc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1535152063141630124689 : Int) * (144545907424951550906290037448395230044373609394719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-221899948002093445940721209729892982400194423839196527456772033788117391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH3) = N3.frac (-221899948002093445940721209729892982400194423839196527456772033788117391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-221899948002093445940721209729892982400194423839196527456772033788117391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223315516151409873171521561966193066556445368415607955340989237326844917813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH3)) = N3.frac (1223315516151409873171521561966193066556445368415607955340989237326844917813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223315516151409873171521561966193066556445368415607955340989237326844917813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223315516151409873171521561966193066556445368415607955340989237326844917813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH3)) = q11EdgeS005G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 2 3 q11EdgeS005G023082P03AtanH3 q11EdgeS005G023082P03AtanH2 q11EdgeS005G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b5badf66a19bf558 : q11EdgeS005G023082P03AtanH1 = N3.frac (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanH1_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 1 5 = q11EdgeS005G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH1 = N3.frac (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5badf66a19bf558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH2 = N3.frac (1223315516151409873171521561966193066556445368415607955340989237326844917813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2475aaa8e53caf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1535152063141630124689 : Int) * (1223315516151409873171521561966193066556445368415607955340989237326844917813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1877975338493005016244342252441811897085547377289052227426250593231787230056900456975821147185157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH2) = N3.frac (-1877975338493005016244342252441811897085547377289052227426250593231787230056900456975821147185157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1877975338493005016244342252441811897085547377289052227426250593231787230056900456975821147185157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH2)) = N3.frac (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH2)) = q11EdgeS005G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 1 4 q11EdgeS005G023082P03AtanH2 q11EdgeS005G023082P03AtanH1 q11EdgeS005G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bcc3c15a45e1829 : q11EdgeS005G023082P03AtanH0 = N3.frac (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanH0_exact : hsum (-q11EdgeS005G023082P03AtanDown ^ 2) 0 6 = q11EdgeS005G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge8 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (-1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P03AtanH0 = N3.frac (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bcc3c15a45e1829
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P03AtanH1 = N3.frac (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5badf66a19bf558
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1535152063141630124689 : Int) * (2465187051150158140150005728373390880469038175944644897061406806441431996046582934819545389264560123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3784436987603196541063629541625742292931017978977743959189182473723440633091172938464611333162499298806818441229227176747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH1) = N3.frac (-3784436987603196541063629541625742292931017978977743959189182473723440633091172938464611333162499298806818441229227176747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3784436987603196541063629541625742292931017978977743959189182473723440633091172938464611333162499298806818441229227176747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH1)) = N3.frac (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P03AtanDown ^ 2)) * q11EdgeS005G023082P03AtanH1)) = q11EdgeS005G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P03AtanDown ^ 2) 0 5 q11EdgeS005G023082P03AtanH1 q11EdgeS005G023082P03AtanH0 q11EdgeS005G023082P03AtanH1_exact hBridge33
theorem q11EdgeS005G023082P03AtanP0_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_657f5d5376eebd25 : q11EdgeS005G023082P03AtanP1 = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP1_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP1 = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_657f5d5376eebd25
  have hBridge2 : q11EdgeS005G023082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP0 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1535152063141630124689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1535152063141630124689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP0 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 0 q11EdgeS005G023082P03AtanP0 q11EdgeS005G023082P03AtanP1 q11EdgeS005G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_397ec8397abed04f : q11EdgeS005G023082P03AtanP2 = N3.frac (2356691856968003525218590259033421687346721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP2_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP2 = N3.frac (2356691856968003525218590259033421687346721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397ec8397abed04f
  have hBridge2 : q11EdgeS005G023082P03AtanP1 = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_657f5d5376eebd25
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1535152063141630124689 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2356691856968003525218590259033421687346721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP1 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (2356691856968003525218590259033421687346721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2356691856968003525218590259033421687346721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2356691856968003525218590259033421687346721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP1 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 1 q11EdgeS005G023082P03AtanP1 q11EdgeS005G023082P03AtanP2 q11EdgeS005G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e996078cedb789c0 : q11EdgeS005G023082P03AtanP3 = N3.frac (3617880366413510098286520654866962183646964061632655868805294769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP3_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP3 = N3.frac (3617880366413510098286520654866962183646964061632655868805294769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e996078cedb789c0
  have hBridge2 : q11EdgeS005G023082P03AtanP2 = N3.frac (2356691856968003525218590259033421687346721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397ec8397abed04f
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2356691856968003525218590259033421687346721 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3617880366413510098286520654866962183646964061632655868805294769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP2 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (3617880366413510098286520654866962183646964061632655868805294769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3617880366413510098286520654866962183646964061632655868805294769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3617880366413510098286520654866962183646964061632655868805294769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP2 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 2 q11EdgeS005G023082P03AtanP2 q11EdgeS005G023082P03AtanP3 q11EdgeS005G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d3fadabe6552e452 : q11EdgeS005G023082P03AtanP4 = N3.frac (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP4_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP4 = N3.frac (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d3fadabe6552e452
  have hBridge2 : q11EdgeS005G023082P03AtanP3 = N3.frac (3617880366413510098286520654866962183646964061632655868805294769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e996078cedb789c0
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3617880366413510098286520654866962183646964061632655868805294769 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP3 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP3 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 3 q11EdgeS005G023082P03AtanP3 q11EdgeS005G023082P03AtanP4 q11EdgeS005G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de524b6078b4bdea : q11EdgeS005G023082P03AtanP5 = N3.frac (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP5_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP5 = N3.frac (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de524b6078b4bdea
  have hBridge2 : q11EdgeS005G023082P03AtanP4 = N3.frac (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d3fadabe6552e452
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5553996508699296785860915391365608552365403531678798041970840541566579970596869451841 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP4 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP4 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 4 q11EdgeS005G023082P03AtanP4 q11EdgeS005G023082P03AtanP5 q11EdgeS005G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e66986612c090cdd : q11EdgeS005G023082P03AtanP6 = N3.frac (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanP6_exact : (q11EdgeS005G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P03AtanP6 = N3.frac (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e66986612c090cdd
  have hBridge2 : q11EdgeS005G023082P03AtanP5 = N3.frac (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de524b6078b4bdea
  have hBridge3 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39181016617 : Int) * (-39181016617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1535152063141630124689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P03AtanDown ^ 2) = (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanDown) := pow_two q11EdgeS005G023082P03AtanDown
  have hBridge10 : (q11EdgeS005G023082P03AtanDown ^ 2) = N3.frac (1535152063141630124689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8526229199011136125513005571111464735504983134742069555573365571411951694920474488966314872200295910602449 : Int) * (1535152063141630124689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P03AtanP5 * (q11EdgeS005G023082P03AtanDown ^ 2)) = N3.frac (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P03AtanP5 * (q11EdgeS005G023082P03AtanDown ^ 2)) = q11EdgeS005G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P03AtanDown ^ 2) 5 q11EdgeS005G023082P03AtanP5 q11EdgeS005G023082P03AtanP6 q11EdgeS005G023082P03AtanP5_exact hBridge19
def q11EdgeS005G023082P03AtanSeries : QI := ⟨((-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433 : Rat) / (45045 * 2 ^ 520)), ((-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G023082P03AtanShifted : QI := ⟨((6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G023082P03AtanPositive : QI := ⟨((6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G023082P03AtanValue : QI := ⟨((-117655373173 : Rat) / 274877906944), ((-235310746345 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_22e47b412e0516ff : q11EdgeS005G023082P03AtanSeries.lo = N3.frac (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fff55251e77df88e : q11EdgeS005G023082P03AtanSeries.hi = N3.frac (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanSeries_exact : atser q11EdgeS005G023082P03AtanRatio = q11EdgeS005G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P03AtanRatio q11EdgeS005G023082P03AtanDown q11EdgeS005G023082P03AtanUp q11EdgeS005G023082P03AtanH0 q11EdgeS005G023082P03AtanP6 q11EdgeS005G023082P03AtanSeries
    q11EdgeS005G023082P03AtanDown_exact q11EdgeS005G023082P03AtanUp_exact q11EdgeS005G023082P03AtanH0_exact q11EdgeS005G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03AtanDown = N3.frac (-39181016617) (1099511627776) := by simp only [q11EdgeS005G023082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P03AtanUp = N3.frac (-4897627077) (137438953472) := by simp only [q11EdgeS005G023082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P03AtanH0 = N3.frac (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bcc3c15a45e1829
  have hBridge7 : q11EdgeS005G023082P03AtanP6 = N3.frac (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e66986612c090cdd
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-39181016617 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-39181016617 : Int) * (8943711390583535066616696301448810402259499554174281727999045487939620569655263566453256537782515086626597672444340837371093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-350423704612105664771710979756708281545811906378206624098770075423101146632337887758719728160620611941169917878215241356648489428452381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) = N3.frac (-350423704612105664771710979756708281545811906378206624098770075423101146632337887758719728160620611941169917878215241356648489428452381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082P03AtanDown) = N3.frac (39181016617) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39181016617) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39181016617 : Int) * (13089058345680354087638057240778217624789892612886492217882306703815998048079967485011940703377208346442376164803608648978763361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) = N3.frac (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat)) = N3.frac (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-350423704612105664771710979756708281545811906378206624098770075423101146632337887758719728160620611941169917878215241356648489428452381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) - (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat))) = N3.frac (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-350423704612105664771710979756708281545811906378206624098770075423101146632337887758719728160620611941169917878215241356648489428452381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (512842612542984483678190595032528514768535053599151199923687843512505116832260770975072547142441068241029833346134921017201847327451769737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5507271436037599154227693189753988827954675135928966218466296384491273149111106264909811661592377662037743754787827954649565293880485122211811401149250691727023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) + (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat))) = N3.frac (-5507271436037599154227693189753988827954675135928966218466296384491273149111106264909811661592377662037743754787827954649565293880485122211811401149250691727023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4897627077 : Int) * 1099511627776 - (-39181016617 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082P03AtanUp - q11EdgeS005G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5507271436037599154227693189753988827954675135928966218466296384491273149111106264909811661592377662037743754787827954649565293880485122211811401149250691727023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) + (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P03AtanUp - q11EdgeS005G023082P03AtanDown)) = N3.frac (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082P03AtanSeries.lo = N3.frac (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e47b412e0516ff
  have hBridge53 : q11EdgeS005G023082P03AtanSeries.hi = N3.frac (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff55251e77df88e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) - (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat))) = q11EdgeS005G023082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082P03AtanDown * q11EdgeS005G023082P03AtanH0) + (((-q11EdgeS005G023082P03AtanDown) * q11EdgeS005G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P03AtanUp - q11EdgeS005G023082P03AtanDown)) = q11EdgeS005G023082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_feca3e6e02c98851 : q11EdgeS005G023082P03AtanShifted.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4087084b23a983f3 : q11EdgeS005G023082P03AtanShifted.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanShifted_exact : atanS q11EdgeS005G023082P03AtanReduced = q11EdgeS005G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P03AtanReduced q11EdgeS005G023082P03AtanRatio q11EdgeS005G023082P03AtanIndex q11EdgeS005G023082P03AtanSeries q11EdgeS005G023082P03AtanShifted
    q11EdgeS005G023082P03AtanIndex_exact q11EdgeS005G023082P03AtanRatio_exact q11EdgeS005G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P03AtanSeries.lo = N3.frac (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e47b412e0516ff
  have hBridge9 : q11EdgeS005G023082P03AtanSeries.hi = N3.frac (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff55251e77df88e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5507271436037599157781692494676871299844535959504388825812244305933390964582263020451472121239944804894996506484944557559902038969200124861020203128491456004433 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G023082P03AtanSeries.lo) = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5507271435896979990778709319691404780738641959686520615129952759000822423864781394934675319234058473625248758946933550537201532552159668147337860337628850749103 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G023082P03AtanSeries.hi) = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P03AtanShifted.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feca3e6e02c98851
  have hBridge21 : q11EdgeS005G023082P03AtanShifted.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4087084b23a983f3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G023082P03AtanSeries.lo) = q11EdgeS005G023082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G023082P03AtanSeries.hi) = q11EdgeS005G023082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_888c203368917d6c : q11EdgeS005G023082P03AtanPositive.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62214c6a2118c8af : q11EdgeS005G023082P03AtanPositive.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P03AtanPositive_exact : atanP q11EdgeS005G023082P03AtanMagnitude = q11EdgeS005G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P03AtanMagnitude q11EdgeS005G023082P03AtanReduced q11EdgeS005G023082P03AtanShifted q11EdgeS005G023082P03AtanPositive
    q11EdgeS005G023082P03AtanReduced_exact q11EdgeS005G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03AtanMagnitude = N3.frac (1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1015537004555793632107 : Int) * 1 ≤ (1 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P03AtanShifted.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feca3e6e02c98851
  have hBridge10 : q11EdgeS005G023082P03AtanShifted.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4087084b23a983f3
  have hBridge11 : q11EdgeS005G023082P03AtanPositive.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_888c203368917d6c
  have hBridge12 : q11EdgeS005G023082P03AtanPositive.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62214c6a2118c8af
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P03AtanShifted.lo = q11EdgeS005G023082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P03AtanShifted.hi = q11EdgeS005G023082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P03AtanValue_exact : atanI q11EdgeS005G023082P03AtanArgument = q11EdgeS005G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P03AtanArgument q11EdgeS005G023082P03AtanMagnitude q11EdgeS005G023082P03AtanPositive q11EdgeS005G023082P03AtanValue
    q11EdgeS005G023082P03AtanMagnitude_exact q11EdgeS005G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03AtanArgument = N3.frac (-1015537004555793632107) (2225902330362500000000) := by simp only [q11EdgeS005G023082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2225902330362500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1015537004555793632107 : Int) * 1 < (0 : Int) * 2225902330362500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P03AtanPositive.lo = N3.frac (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_888c203368917d6c
  have hBridge10 : q11EdgeS005G023082P03AtanPositive.hi = N3.frac (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62214c6a2118c8af
  have hBridge11 : (-q11EdgeS005G023082P03AtanPositive.hi) = N3.frac (-1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-470621492692 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300027601421199738523647853497100113016885251677804571391073659137297097459693463559282496077271506823406189641154126302186583694464260875541224012443875833968423736593874944 rfl
  have hInt14 : (-1262252819127021970531460900963506247381200107113364553046552076707354002427786411957028669405188679888699437039148750492229266300802983679544049637367691825191727818461032781 : Int) * 1099511627776 < ((-470621492692 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2648969997232434472171234744374883963215087567602392497454423534380509839721277842935055530099135548353827624089364741670017242727723889726202446492824962566031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P03AtanPositive.hi)) = N3.frac (-470621492692) 1099511627776 := root129_rdn_cert (-470621492692 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P03AtanPositive.lo) = N3.frac (-6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-470621492690 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1500138395982121958515742837019827425523864077050332159877168122276734878647701037044922608736718686916585942362151906884331077927991486353721742716477280475607823151332851711 rfl
  have hInt19 : (-6311264095621699363846040888228389565113820106054304942068941794948051012581382733005176687637023565334793753394442881829243955082052649154592098890498830585385643090853038463 : Int) * 1099511627776 ≤ (-470621492690 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13244849597286049094958670152340092955636000019350653184350317845312299807257155495426767522145316588969583126290442432976688054182949266654996609809866911524392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P03AtanPositive.lo)) = N3.frac (-470621492690) 1099511627776 := root129_rup_cert (-470621492690 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P03AtanValue.lo = N3.frac (-117655373173) (274877906944) := by simp only [q11EdgeS005G023082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P03AtanValue.hi = N3.frac (-235310746345) (549755813888) := by simp only [q11EdgeS005G023082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-470621492692 : Int) * 274877906944 = (-117655373173 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P03AtanPositive.hi)) = q11EdgeS005G023082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-470621492690 : Int) * 549755813888 = (-235310746345 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P03AtanPositive.lo)) = q11EdgeS005G023082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P03 : EV := ⟨⟨((32135292519 : Rat) / 549755813888), ((64270585041 : Rat) / 1099511627776)⟩, ⟨((-203788607119 : Rat) / 2199023255552), ((-50947151779 : Rat) / 549755813888)⟩, ⟨((-117655373173 : Rat) / 274877906944), ((-235310746345 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G023082P03AtU_exact : edge q11EdgeS005G023082P03U q11EdgeS005G023082Y = q11EdgeS005G023082P03 := by
  refine q11Edge082_exact q11EdgeS005G023082P03U q11EdgeS005G023082Y q11EdgeS005G023082P03LogArgument q11EdgeS005G023082P03AtanArgument q11EdgeS005G023082P03LogValue q11EdgeS005G023082P03AtanValue q11EdgeS005G023082P03
    q11EdgeS005G023082P03LogArgument_exact q11EdgeS005G023082P03AtanArgument_exact q11EdgeS005G023082P03LogValue_exact q11EdgeS005G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P03U = N3.frac (-3046611013667380896321) (8052581286980625511250) := by simp only [q11EdgeS005G023082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (8052581286980625511250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3046611013667380896321 : Int) * 1 < (0 : Int) * 8052581286980625511250 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P03LogValue.lo = N3.frac (-203788607119) (1099511627776) := by simp only [q11EdgeS005G023082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P03LogValue.hi = N3.frac (-50947151779) (274877906944) := by simp only [q11EdgeS005G023082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-203788607119 : Int) * (2199023255552 : Int) = (-203788607119 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) = N3.frac (-203788607119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-50947151779 : Int) * (549755813888 : Int) = (-50947151779 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) = N3.frac (-50947151779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P03AtanValue.lo = N3.frac (-117655373173) (274877906944) := by simp only [q11EdgeS005G023082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P03AtanValue.hi = N3.frac (-235310746345) (549755813888) := by simp only [q11EdgeS005G023082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-50947151779 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-600702965667 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-600702965667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3046611013667380896321 : Int) * (-600702965667 : Int) * (4426953379323312276024579850240000 : Int) = (1830108271143740774320525349611107 : Int) * 8052581286980625511250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (1830108271143740774320525349611107) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-117655373173 : Int) * (13834229310385350862576812032 : Int) = (-4910425674852192484972734375 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.lo) = N3.frac (-4910425674852192484972734375) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1830108271143740774320525349611107 : Int) * 13834229310385350862576812032 + (-4910425674852192484972734375 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (258772055191039179129250349611107 : Int) * 4426953379323312276024579850240000 * 13834229310385350862576812032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.lo)) = N3.frac (258772055191039179129250349611107) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-203788607119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2402811862671 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2402811862671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8052581286980625511250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3046611013667380896321 : Int) * (-2402811862671 : Int) * (17707813517293249104098319400960000 : Int) = (7320433084584102930323103541133391 : Int) * 8052581286980625511250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (7320433084584102930323103541133391) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-235310746345 : Int) * (27668458620770701725153624064 : Int) = (-9820851349662649301251171875 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.hi) = N3.frac (-9820851349662649301251171875) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7320433084584102930323103541133391 : Int) * 27668458620770701725153624064 + (-9820851349662649301251171875 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (1035088220800007377522353541133391 : Int) * 17707813517293249104098319400960000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.hi)) = N3.frac (1035088220800007377522353541133391) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt79 : (64270585038 : Int) * 4426953379323312276024579850240000 ≤ (258772055191039179129250349611107 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (258772055191039179129250349611107 : Int) * 1099511627776 < ((64270585038 : Int)+1) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.lo))) = N3.frac (64270585038) 1099511627776 := root129_rdn_cert (64270585038 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt83 : ((64270585041 : Int)-1) * 17707813517293249104098319400960000 < (1035088220800007377522353541133391 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1035088220800007377522353541133391 : Int) * 1099511627776 ≤ (64270585041 : Int) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.hi))) = N3.frac (64270585041) 1099511627776 := root129_rup_cert (64270585041 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P03.g.lo = N3.frac (32135292519) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (64270585038 : Int) * 549755813888 = (32135292519 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.lo))) = q11EdgeS005G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P03.g.hi = N3.frac (64270585041) (1099511627776) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (64270585041 : Int) * 1099511627776 = (64270585041 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P03AtanValue.hi))) = q11EdgeS005G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P03.l.lo = N3.frac (-203788607119) (2199023255552) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-203788607119 : Int) * 2199023255552 = (-203788607119 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.lo) = q11EdgeS005G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P03.l.hi = N3.frac (-50947151779) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-50947151779 : Int) * 549755813888 = (-50947151779 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P03LogValue.hi) = q11EdgeS005G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P03.a.lo = N3.frac (-117655373173) (274877906944) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-117655373173 : Int) * 274877906944 = (-117655373173 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P03AtanValue.lo = q11EdgeS005G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P03.a.hi = N3.frac (-235310746345) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-235310746345 : Int) * 549755813888 = (-235310746345 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P03AtanValue.hi = q11EdgeS005G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P03_exact : edge (q11EdgeS005G023082X - pinnedEdge 3) q11EdgeS005G023082Y = q11EdgeS005G023082P03 := by
  rw [q11EdgeS005G023082P03U_exact]
  exact q11EdgeS005G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
