/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G033.Coordinates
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

def q11EdgeS005G033082P02U : Rat := ((-116041363302452211981691 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082P02LogArgument : Rat := ((18529572731745575932404252402283748901319219481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082P02AtanArgument : Rat := ((-116041363302452211981691 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082P02U_exact : q11EdgeS005G033082X - pinnedEdge 2 = q11EdgeS005G033082P02U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (16 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-116041363302452211981691 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 2) = N3.frac (-116041363302452211981691) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P02U = N3.frac (-116041363302452211981691) (198130364968397742205000) := by simp only [q11EdgeS005G033082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-116041363302452211981691 : Int) * 198130364968397742205000 = (-116041363302452211981691 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 2) = q11EdgeS005G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P02LogArgument_exact : q11EdgeS005G033082P02U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P02LogArgument := by
  have hBridge1 : q11EdgeS005G033082P02U = N3.frac (-116041363302452211981691) (198130364968397742205000) := by simp only [q11EdgeS005G033082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-116041363302452211981691 : Int) * (-116041363302452211981691 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (13465597997091702932918049902283748901319219481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02U * q11EdgeS005G033082P02U) = N3.frac (13465597997091702932918049902283748901319219481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02U ^ 2) = (q11EdgeS005G033082P02U * q11EdgeS005G033082P02U) := pow_two q11EdgeS005G033082P02U
  have hBridge8 : (q11EdgeS005G033082P02U ^ 2) = N3.frac (13465597997091702932918049902283748901319219481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((13465597997091702932918049902283748901319219481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P02U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P02LogArgument = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 = (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P02U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P02AtanArgument_exact : q11EdgeS005G033082P02U / q11EdgeS005G033082Y = q11EdgeS005G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P02U = N3.frac (-116041363302452211981691) (198130364968397742205000) := by simp only [q11EdgeS005G033082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-116041363302452211981691 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-116041363302452211981691 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02U / q11EdgeS005G033082Y) = N3.frac (-116041363302452211981691) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P02AtanArgument = N3.frac (-116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-116041363302452211981691 : Int) * 71161609977950000000000 = (-116041363302452211981691 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P02U / q11EdgeS005G033082Y) = q11EdgeS005G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P02LogK : Int := -1
def q11EdgeS005G033082P02LogDown : Rat := ((518994974635 : Rat) / 549755813888)
def q11EdgeS005G033082P02LogUp : Rat := ((1037989949271 : Rat) / 1099511627776)
def q11EdgeS005G033082P02LogY : Rat := ((-30760839253 : Rat) / 1068750788523)
theorem q11EdgeS005G033082P02LogK_exact : logRed q11EdgeS005G033082P02LogArgument = q11EdgeS005G033082P02LogK := by
  have hBridge1 : q11EdgeS005G033082P02LogArgument = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4288061189072053220976338968973983331607781079 : Int) * 18529572731745575932404252402283748901319219481 + (2024064277118572793215705429205195964896628104 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P02LogArgument.num = (18529572731745575932404252402283748901319219481 : Int) ∧ q11EdgeS005G033082P02LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-4288061189072053220976338968973983331607781079) (2024064277118572793215705429205195964896628104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 18529572731745575932404252402283748901319219481 := by decide +kernel
  have hInt6 : (18529572731745575932404252402283748901319219481 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 18529572731745575932404252402283748901319219481 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19627820761255245628751906173870819131012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18529572731745575932404252402283748901319219481 : Int) * 2 * (19627820761255245628751906173870819131012500000 : Int) = (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P02LogArgument / pow2z (-1 : Int)) = N3.frac (18529572731745575932404252402283748901319219481) (19627820761255245628751906173870819131012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (19627820761255245628751906173870819131012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (18529572731745575932404252402283748901319219481 : Int) * 3 ≤ (4 : Int) * 19627820761255245628751906173870819131012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (19627820761255245628751906173870819131012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 19627820761255245628751906173870819131012500000 ≤ (18529572731745575932404252402283748901319219481 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (153 : Int) - 154 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18529572731745575932404252402283748901319219481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G033082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G033082P02LogDown_exact : rdn (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK) = q11EdgeS005G033082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G033082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082P02LogArgument = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19627820761255245628751906173870819131012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (18529572731745575932404252402283748901319219481 : Int) * 2 * (19627820761255245628751906173870819131012500000 : Int) = (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK) = N3.frac (18529572731745575932404252402283748901319219481) (19627820761255245628751906173870819131012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (19627820761255245628751906173870819131012500000 : Nat) := by decide +kernel
  have hInt18 : (1037989949270 : Int) * 19627820761255245628751906173870819131012500000 ≤ (18529572731745575932404252402283748901319219481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (18529572731745575932404252402283748901319219481 : Int) * 1099511627776 < ((1037989949270 : Int)+1) * 19627820761255245628751906173870819131012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK)) = N3.frac (1037989949270) 1099511627776 := root129_rdn_cert (1037989949270 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P02LogDown = N3.frac (518994974635) (549755813888) := by simp only [q11EdgeS005G033082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037989949270 : Int) * 549755813888 = (518994974635 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK)) = q11EdgeS005G033082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082P02LogUp_exact : rup (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK) = q11EdgeS005G033082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G033082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G033082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082P02LogArgument = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19627820761255245628751906173870819131012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18529572731745575932404252402283748901319219481 : Int) * 2 * (19627820761255245628751906173870819131012500000 : Int) = (18529572731745575932404252402283748901319219481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK) = N3.frac (18529572731745575932404252402283748901319219481) (19627820761255245628751906173870819131012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (19627820761255245628751906173870819131012500000 : Nat) := by decide +kernel
  have hInt25 : ((1037989949271 : Int)-1) * 19627820761255245628751906173870819131012500000 < (18529572731745575932404252402283748901319219481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (18529572731745575932404252402283748901319219481 : Int) * 1099511627776 ≤ (1037989949271 : Int) * 19627820761255245628751906173870819131012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK)) = N3.frac (1037989949271) 1099511627776 := root129_rup_cert (1037989949271 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082P02LogUp = N3.frac (1037989949271) (1099511627776) := by simp only [q11EdgeS005G033082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1037989949271 : Int) * 1099511627776 = (1037989949271 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082P02LogArgument / pow2z q11EdgeS005G033082P02LogK)) = q11EdgeS005G033082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082P02LogY_exact : logCoordinate q11EdgeS005G033082P02LogDown = q11EdgeS005G033082P02LogY := by
  have hBridge1 : q11EdgeS005G033082P02LogDown = N3.frac (518994974635) (549755813888) := by simp only [q11EdgeS005G033082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((518994974635 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-30760839253 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P02LogDown - (1 : Rat)) = N3.frac (-30760839253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((518994974635 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1068750788523 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P02LogDown + (1 : Rat)) = N3.frac (1068750788523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-30760839253 : Int) * 549755813888 * (1068750788523 : Int) = (-30760839253 : Int) * 549755813888 * (1068750788523 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P02LogDown - (1 : Rat)) / (q11EdgeS005G033082P02LogDown + (1 : Rat))) = N3.frac (-30760839253) (1068750788523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P02LogDown = ((q11EdgeS005G033082P02LogDown - (1 : Rat)) / (q11EdgeS005G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P02LogDown = N3.frac (-30760839253) (1068750788523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-30760839253 : Int) * 1068750788523 = (-30760839253 : Int) * 1068750788523 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P02LogDown = q11EdgeS005G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P02LogH0 : Rat := ((249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836 : Rat) / 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955)
def q11EdgeS005G033082P02LogH1 : Rat := ((72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209 : Rat) / 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395)
def q11EdgeS005G033082P02LogH2 : Rat := ((38272358780145380909854518659865622676472763540797174570711528071737776416 : Rat) / 191248555555439771143691185789477299488845500117331150681335235268216590755)
def q11EdgeS005G033082P02LogH3 : Rat := ((4786930756800688113139620119880818507834106969517 : Rat) / 33486924508403196839305870192103053846777436777919)
def q11EdgeS005G033082P02LogH4 : Rat := ((465667658916215448300700 : Rat) / 4188170242551292317912273)
def q11EdgeS005G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P02LogP1 : Rat := ((946229231548905598009 : Rat) / 1142228247968534268521529)
def q11EdgeS005G033082P02LogP2 : Rat := ((895349758637632405092599757683617904764081 : Rat) / 1304685370457267409323605332159859240783536497841)
def q11EdgeS005G033082P02LogP3 : Rat := ((847206114083185013023654580953026518334562379688898491368314729 : Rat) / 1490248484847582632288502746411511424588406494420762213101313521570518889)
def q11EdgeS005G033082P02LogP4 : Rat := ((801651190292466603591809405289945100586993683439424604480949525570666119996267774561 : Rat) / 1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281)
def q11EdgeS005G033082P02LogP5 : Rat := ((758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049 : Rat) / 1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649)
def q11EdgeS005G033082P02LogP6 : Rat := ((717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441 : Rat) / 2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321)
theorem q11EdgeS005G033082P02LogH6_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 6 0 = q11EdgeS005G033082P02LogH6 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P02LogH5_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 5 1 = q11EdgeS005G033082P02LogH5 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1142228247968534268521529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH6)) = q11EdgeS005G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 5 0 q11EdgeS005G033082P02LogH6 q11EdgeS005G033082P02LogH5 q11EdgeS005G033082P02LogH6_exact hBridge32
theorem q11EdgeS005G033082P02LogH4_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 4 2 = q11EdgeS005G033082P02LogH4 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH4 = N3.frac (465667658916215448300700) (4188170242551292317912273) := by simp only [q11EdgeS005G033082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12564510727653876953736819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (1 : Int) * (12564510727653876953736819 : Int) = (946229231548905598009 : Int) * 1142228247968534268521529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH5) = N3.frac (946229231548905598009) (12564510727653876953736819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12564510727653876953736819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4188170242551292317912273 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12564510727653876953736819 + (946229231548905598009 : Int) * 9) * (4188170242551292317912273 : Int) = (465667658916215448300700 : Int) * 9 * 12564510727653876953736819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH5)) = N3.frac (465667658916215448300700) (4188170242551292317912273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4188170242551292317912273 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4188170242551292317912273 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (465667658916215448300700 : Int) * 4188170242551292317912273 = (465667658916215448300700 : Int) * 4188170242551292317912273 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH5)) = q11EdgeS005G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 4 1 q11EdgeS005G033082P02LogH5 q11EdgeS005G033082P02LogH4 q11EdgeS005G033082P02LogH5_exact hBridge32
theorem q11EdgeS005G033082P02LogH3_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 3 3 = q11EdgeS005G033082P02LogH3 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH3 = N3.frac (4786930756800688113139620119880818507834106969517) (33486924508403196839305870192103053846777436777919) := by simp only [q11EdgeS005G033082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH4 = N3.frac (465667658916215448300700) (4188170242551292317912273) := by simp only [q11EdgeS005G033082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4188170242551292317912273 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4783846358343313834186552884586150549539633825417 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (465667658916215448300700 : Int) * (4783846358343313834186552884586150549539633825417 : Int) = (440628351053468421866747899238279756353306300 : Int) * 1142228247968534268521529 * 4188170242551292317912273 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH4) = N3.frac (440628351053468421866747899238279756353306300) (4783846358343313834186552884586150549539633825417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4783846358343313834186552884586150549539633825417 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33486924508403196839305870192103053846777436777919 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4783846358343313834186552884586150549539633825417 + (440628351053468421866747899238279756353306300 : Int) * 7) * (33486924508403196839305870192103053846777436777919 : Int) = (4786930756800688113139620119880818507834106969517 : Int) * 7 * 4783846358343313834186552884586150549539633825417 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH4)) = N3.frac (4786930756800688113139620119880818507834106969517) (33486924508403196839305870192103053846777436777919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33486924508403196839305870192103053846777436777919 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33486924508403196839305870192103053846777436777919 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4786930756800688113139620119880818507834106969517 : Int) * 33486924508403196839305870192103053846777436777919 = (4786930756800688113139620119880818507834106969517 : Int) * 33486924508403196839305870192103053846777436777919 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH4)) = q11EdgeS005G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 3 2 q11EdgeS005G033082P02LogH4 q11EdgeS005G033082P02LogH3 q11EdgeS005G033082P02LogH4_exact hBridge32
theorem q11EdgeS005G033082P02LogH2_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 2 4 = q11EdgeS005G033082P02LogH2 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH2 = N3.frac (38272358780145380909854518659865622676472763540797174570711528071737776416) (191248555555439771143691185789477299488845500117331150681335235268216590755) := by simp only [q11EdgeS005G033082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH3 = N3.frac (4786930756800688113139620119880818507834106969517) (33486924508403196839305870192103053846777436777919) := by simp only [q11EdgeS005G033082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33486924508403196839305870192103053846777436777919 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38249711111087954228738237157895459897769100023466230136267047053643318151 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (4786930756800688113139620119880818507834106969517 : Int) * (38249711111087954228738237157895459897769100023466230136267047053643318151 : Int) = (4529533811485336223256300394032555740732703466188886888896203618891653 : Int) * 1142228247968534268521529 * 33486924508403196839305870192103053846777436777919 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH3) = N3.frac (4529533811485336223256300394032555740732703466188886888896203618891653) (38249711111087954228738237157895459897769100023466230136267047053643318151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38249711111087954228738237157895459897769100023466230136267047053643318151 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191248555555439771143691185789477299488845500117331150681335235268216590755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38249711111087954228738237157895459897769100023466230136267047053643318151 + (4529533811485336223256300394032555740732703466188886888896203618891653 : Int) * 5) * (191248555555439771143691185789477299488845500117331150681335235268216590755 : Int) = (38272358780145380909854518659865622676472763540797174570711528071737776416 : Int) * 5 * 38249711111087954228738237157895459897769100023466230136267047053643318151 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH3)) = N3.frac (38272358780145380909854518659865622676472763540797174570711528071737776416) (191248555555439771143691185789477299488845500117331150681335235268216590755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191248555555439771143691185789477299488845500117331150681335235268216590755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191248555555439771143691185789477299488845500117331150681335235268216590755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38272358780145380909854518659865622676472763540797174570711528071737776416 : Int) * 191248555555439771143691185789477299488845500117331150681335235268216590755 = (38272358780145380909854518659865622676472763540797174570711528071737776416 : Int) * 191248555555439771143691185789477299488845500117331150681335235268216590755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH3)) = q11EdgeS005G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 2 3 q11EdgeS005G033082P02LogH3 q11EdgeS005G033082P02LogH2 q11EdgeS005G033082P02LogH3_exact hBridge32
theorem q11EdgeS005G033082P02LogH1_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 1 5 = q11EdgeS005G033082P02LogH1 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH1 = N3.frac (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209) (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395) := by simp only [q11EdgeS005G033082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH2 = N3.frac (38272358780145380909854518659865622676472763540797174570711528071737776416) (191248555555439771143691185789477299488845500117331150681335235268216590755) := by simp only [q11EdgeS005G033082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191248555555439771143691185789477299488845500117331150681335235268216590755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (38272358780145380909854518659865622676472763540797174570711528071737776416 : Int) * (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) = (36214424638100973829964423577682585794679373720463781027179249706469328184609030911460416755744 : Int) * 1142228247968534268521529 * 191248555555439771143691185789477299488845500117331150681335235268216590755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH2) = N3.frac (36214424638100973829964423577682585794679373720463781027179249706469328184609030911460416755744) (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 + (36214424638100973829964423577682585794679373720463781027179249706469328184609030911460416755744 : Int) * 3) * (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) = (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209 : Int) * 3 * 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH2)) = N3.frac (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209) (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209 : Int) * 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 = (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209 : Int) * 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH2)) = q11EdgeS005G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 1 4 q11EdgeS005G033082P02LogH2 q11EdgeS005G033082P02LogH1 q11EdgeS005G033082P02LogH2_exact hBridge32
theorem q11EdgeS005G033082P02LogH0_exact : hsum (q11EdgeS005G033082P02LogY ^ 2) 0 6 = q11EdgeS005G033082P02LogH0 := by
  have hBridge1 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge8 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P02LogH0 = N3.frac (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836) (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955) := by simp only [q11EdgeS005G033082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P02LogH1 = N3.frac (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209) (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395) := by simp only [q11EdgeS005G033082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (946229231548905598009 : Int) * (72852715270839054629905440539138142816761182856888301016889094706101113431916635628093867983377209 : Int) * (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) = (68935368786977258629541732284885376294530321617619744908705958030631738909409316755645405884200757181197844777566376881 : Int) * 1142228247968534268521529 * 218449502538602860968226428346681380692899510449503511707585746369183932311196079791547222699864395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH1) = N3.frac (68935368786977258629541732284885376294530321617619744908705958030631738909409316755645405884200757181197844777566376881) (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 + (68935368786977258629541732284885376294530321617619744908705958030631738909409316755645405884200757181197844777566376881 : Int) * 1) * (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) = (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836 : Int) * 1 * 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH1)) = N3.frac (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836) (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836 : Int) * 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 = (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836 : Int) * 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P02LogY ^ 2) * q11EdgeS005G033082P02LogH1)) = q11EdgeS005G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 0 5 q11EdgeS005G033082P02LogH1 q11EdgeS005G033082P02LogH0 q11EdgeS005G033082P02LogH1_exact hBridge32
theorem q11EdgeS005G033082P02LogP0_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P02LogP0 := by
  have hBridge1 : q11EdgeS005G033082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P02LogP1_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P02LogP1 := by
  have hBridge1 : q11EdgeS005G033082P02LogP1 = N3.frac (946229231548905598009) (1142228247968534268521529) := by simp only [q11EdgeS005G033082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (946229231548905598009 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP0 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (946229231548905598009 : Int) * 1142228247968534268521529 = (946229231548905598009 : Int) * 1142228247968534268521529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP0 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 0 q11EdgeS005G033082P02LogP0 q11EdgeS005G033082P02LogP1 q11EdgeS005G033082P02LogP0_exact hBridge19
theorem q11EdgeS005G033082P02LogP2_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P02LogP2 := by
  have hBridge1 : q11EdgeS005G033082P02LogP2 = N3.frac (895349758637632405092599757683617904764081) (1304685370457267409323605332159859240783536497841) := by simp only [q11EdgeS005G033082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP1 = N3.frac (946229231548905598009) (1142228247968534268521529) := by simp only [q11EdgeS005G033082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1304685370457267409323605332159859240783536497841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (946229231548905598009 : Int) * (946229231548905598009 : Int) * (1304685370457267409323605332159859240783536497841 : Int) = (895349758637632405092599757683617904764081 : Int) * 1142228247968534268521529 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP1 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (895349758637632405092599757683617904764081) (1304685370457267409323605332159859240783536497841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1304685370457267409323605332159859240783536497841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1304685370457267409323605332159859240783536497841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (895349758637632405092599757683617904764081 : Int) * 1304685370457267409323605332159859240783536497841 = (895349758637632405092599757683617904764081 : Int) * 1304685370457267409323605332159859240783536497841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP1 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 1 q11EdgeS005G033082P02LogP1 q11EdgeS005G033082P02LogP2 q11EdgeS005G033082P02LogP1_exact hBridge19
theorem q11EdgeS005G033082P02LogP3_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P02LogP3 := by
  have hBridge1 : q11EdgeS005G033082P02LogP3 = N3.frac (847206114083185013023654580953026518334562379688898491368314729) (1490248484847582632288502746411511424588406494420762213101313521570518889) := by simp only [q11EdgeS005G033082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP2 = N3.frac (895349758637632405092599757683617904764081) (1304685370457267409323605332159859240783536497841) := by simp only [q11EdgeS005G033082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1304685370457267409323605332159859240783536497841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1490248484847582632288502746411511424588406494420762213101313521570518889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (895349758637632405092599757683617904764081 : Int) * (946229231548905598009 : Int) * (1490248484847582632288502746411511424588406494420762213101313521570518889 : Int) = (847206114083185013023654580953026518334562379688898491368314729 : Int) * 1304685370457267409323605332159859240783536497841 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP2 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (847206114083185013023654580953026518334562379688898491368314729) (1490248484847582632288502746411511424588406494420762213101313521570518889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1490248484847582632288502746411511424588406494420762213101313521570518889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1490248484847582632288502746411511424588406494420762213101313521570518889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (847206114083185013023654580953026518334562379688898491368314729 : Int) * 1490248484847582632288502746411511424588406494420762213101313521570518889 = (847206114083185013023654580953026518334562379688898491368314729 : Int) * 1490248484847582632288502746411511424588406494420762213101313521570518889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP2 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 2 q11EdgeS005G033082P02LogP2 q11EdgeS005G033082P02LogP3 q11EdgeS005G033082P02LogP2_exact hBridge19
theorem q11EdgeS005G033082P02LogP4_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P02LogP4 := by
  have hBridge1 : q11EdgeS005G033082P02LogP4 = N3.frac (801651190292466603591809405289945100586993683439424604480949525570666119996267774561) (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281) := by simp only [q11EdgeS005G033082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP3 = N3.frac (847206114083185013023654580953026518334562379688898491368314729) (1490248484847582632288502746411511424588406494420762213101313521570518889) := by simp only [q11EdgeS005G033082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1490248484847582632288502746411511424588406494420762213101313521570518889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (847206114083185013023654580953026518334562379688898491368314729 : Int) * (946229231548905598009 : Int) * (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 : Int) = (801651190292466603591809405289945100586993683439424604480949525570666119996267774561 : Int) * 1490248484847582632288502746411511424588406494420762213101313521570518889 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP3 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (801651190292466603591809405289945100586993683439424604480949525570666119996267774561) (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (801651190292466603591809405289945100586993683439424604480949525570666119996267774561 : Int) * 1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 = (801651190292466603591809405289945100586993683439424604480949525570666119996267774561 : Int) * 1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP3 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 3 q11EdgeS005G033082P02LogP3 q11EdgeS005G033082P02LogP4 q11EdgeS005G033082P02LogP3_exact hBridge19
theorem q11EdgeS005G033082P02LogP5_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P02LogP5 := by
  have hBridge1 : q11EdgeS005G033082P02LogP5 = N3.frac (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049) (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649) := by simp only [q11EdgeS005G033082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP4 = N3.frac (801651190292466603591809405289945100586993683439424604480949525570666119996267774561) (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281) := by simp only [q11EdgeS005G033082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (801651190292466603591809405289945100586993683439424604480949525570666119996267774561 : Int) * (946229231548905598009 : Int) * (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 : Int) = (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049 : Int) * 1702203915885217098453712428675439330074541639866261130188979841837796875152177245128939397661281 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP4 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049) (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049 : Int) * 1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 = (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049 : Int) * 1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP4 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 4 q11EdgeS005G033082P02LogP4 q11EdgeS005G033082P02LogP5 q11EdgeS005G033082P02LogP4_exact hBridge19
theorem q11EdgeS005G033082P02LogP6_exact : (q11EdgeS005G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P02LogP6 := by
  have hBridge1 : q11EdgeS005G033082P02LogP6 = N3.frac (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441) (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321) := by simp only [q11EdgeS005G033082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P02LogP5 = N3.frac (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049) (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649) := by simp only [q11EdgeS005G033082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge10 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge9.trans hBridge8
  have hInt11 : (1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (758545789760706165411972688118295373505676645155227603316311026180030139263333502777963508234501302449049 : Int) * (946229231548905598009 : Int) * (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 : Int) = (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441 : Int) * 1944305396526749804127581378567711285075033106979774536157831691982971576794604112078943480378334628009487340400198218649 * 1142228247968534268521529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P02LogP5 * (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441) (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441 : Int) * 2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 = (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441 : Int) * 2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P02LogP5 * (q11EdgeS005G033082P02LogY ^ 2)) = q11EdgeS005G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02LogY ^ 2) 5 q11EdgeS005G033082P02LogP5 q11EdgeS005G033082P02LogP6 q11EdgeS005G033082P02LogP5_exact hBridge19
def q11EdgeS005G033082P02LogPositive : QI := ⟨((-206358317331 : Rat) / 274877906944), ((-412716634661 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082P02LogPositive_exact : logPos q11EdgeS005G033082P02LogArgument q11EdgeS005G033082P02LogK = q11EdgeS005G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P02LogArgument q11EdgeS005G033082P02LogK q11EdgeS005G033082P02LogDown q11EdgeS005G033082P02LogUp q11EdgeS005G033082P02LogY q11EdgeS005G033082P02LogH0 q11EdgeS005G033082P02LogP6 q11EdgeS005G033082P02LogPositive
    q11EdgeS005G033082P02LogDown_exact q11EdgeS005G033082P02LogUp_exact q11EdgeS005G033082P02LogY_exact q11EdgeS005G033082P02LogH0_exact q11EdgeS005G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02LogDown = N3.frac (518994974635) (549755813888) := by simp only [q11EdgeS005G033082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P02LogUp = N3.frac (1037989949271) (1099511627776) := by simp only [q11EdgeS005G033082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P02LogY = N3.frac (-30760839253) (1068750788523) := by simp only [q11EdgeS005G033082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P02LogH0 = N3.frac (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836) (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955) := by simp only [q11EdgeS005G033082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P02LogP6 = N3.frac (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441) (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321) := by simp only [q11EdgeS005G033082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (518994974635 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1068750788523 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-30760839253 : Int) * 1 < (0 : Int) * 1068750788523 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P02LogY) = N3.frac (30760839253) (1068750788523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30760839253) (1068750788523))
  have hInt18 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-30760839253 : Int) * (249588127923053202121669151981807833627590445717355351885163773095845317427550270366886725387770478018398739862803004436836 : Int) * (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) = (-7677540282498240303431583332161217150554477566430190251618773339780263971541633340332491893712761766382933613377446493486957987923508 : Int) * 1068750788523 * 249519192554266224863039610249522948251295915395737732140255067137814685688640861050131079981886277261217542018025438059955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0) = N3.frac (-7677540282498240303431583332161217150554477566430190251618773339780263971541633340332491893712761766382933613377446493486957987923508) (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7677540282498240303431583332161217150554477566430190251618773339780263971541633340332491893712761766382933613377446493486957987923508 : Int) * (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) = (-15355080564996480606863166664322434301108955132860380503237546679560527943083266680664983787425523532765867226754892986973915975847016 : Int) * 1 * 266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) = N3.frac (-15355080564996480606863166664322434301108955132860380503237546679560527943083266680664983787425523532765867226754892986973915975847016) (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2373525085352463997490848580503627197903823711313240169071195029953731108791211661282839377172974122067701393815102116971676728116863212264716454323805377883 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30760839253 : Int) * (717758199739930699260539321606769608523082357007722344381081132289994321641156865316112401211937057319500585178003617598343441 : Int) * (2373525085352463997490848580503627197903823711313240169071195029953731108791211661282839377172974122067701393815102116971676728116863212264716454323805377883 : Int) = (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 1068750788523 * 2220840546590515722383737655496289939651734855960997747029116771287473462342713183082678000720906628880695830570464288240902710208688140705794321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) = N3.frac (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573) (2373525085352463997490848580503627197903823711313240169071195029953731108791211661282839377172974122067701393815102116971676728116863212264716454323805377883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1068750788523 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-30760839253 : Int) * (-30760839253 : Int) * (1142228247968534268521529 : Int) = (946229231548905598009 : Int) * 1068750788523 * 1068750788523 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) = N3.frac (946229231548905598009) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P02LogY ^ 2) = (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogY) := pow_two q11EdgeS005G033082P02LogY
  have hBridge39 : (q11EdgeS005G033082P02LogY ^ 2) = N3.frac (946229231548905598009) (1142228247968534268521529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1142228247968534268521529 - (946229231548905598009 : Int) * 1) * (1142228247968534268521529 : Int) = (1141282018736985362923520 : Int) * 1 * 1142228247968534268521529 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2)) = N3.frac (1141282018736985362923520) (1142228247968534268521529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2373525085352463997490848580503627197903823711313240169071195029953731108791211661282839377172974122067701393815102116971676728116863212264716454323805377883 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1142228247968534268521529 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2371558841896684061406421975659660855804320096053649019253298003721028370218839668250887313732534911822371708935905955763184713376065743614557315216221143040 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1141282018736985362923520 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 1142228247968534268521529 * (2371558841896684061406421975659660855804320096053649019253298003721028370218839668250887313732534911822371708935905955763184713376065743614557315216221143040 : Int) = (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 2373525085352463997490848580503627197903823711313240169071195029953731108791211661282839377172974122067701393815102116971676728116863212264716454323805377883 * (1141282018736985362923520 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))) = N3.frac (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573) (2371558841896684061406421975659660855804320096053649019253298003721028370218839668250887313732534911822371708935905955763184713376065743614557315216221143040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2371558841896684061406421975659660855804320096053649019253298003721028370218839668250887313732534911822371708935905955763184713376065743614557315216221143040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * (1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 : Int) = (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 1 * 2371558841896684061406421975659660855804320096053649019253298003721028370218839668250887313732534911822371708935905955763184713376065743614557315216221143040 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2)))) = N3.frac (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573) (1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G033082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G033082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G033082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G033082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1037989949271 : Int) * 549755813888 - (518994974635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1037989949270 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (518994974635 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1037989949270 : Int) = (1 : Int) * 1099511627776 * (518994974635 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) / q11EdgeS005G033082P02LogDown) = N3.frac (1) (1037989949270) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15355080564996480606863166664322434301108955132860380503237546679560527943083266680664983787425523532765867226754892986973915975847016 : Int) * 1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 - (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465) * (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) = (-5257343203526469953543814822370290975828423282286848639170332386373664533269095086091799140029742555509617776431862003346282291185110243106115154710175962017 : Int) * 266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 * 1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) = N3.frac (-5257343203526469953543814822370290975828423282286848639170332386373664533269095086091799140029742555509617776431862003346282291185110243106115154710175962017) (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5257343203526469953543814822370290975828423282286848639170332386373664533269095086091799140029742555509617776431862003346282291185110243106115154710175962017 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040) * (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Int) = (-6536975594334149626562498353729354136426940144280756132835039377345042631825087015148327418739443118688190957415845827583100425002509976902692730254089511335773943559788497 : Int) * 91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogK : Rat) * L2.hi)) = N3.frac (-6536975594334149626562498353729354136426940144280756132835039377345042631825087015148327418739443118688190957415845827583100425002509976902692730254089511335773943559788497) (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15355080564996480606863166664322434301108955132860380503237546679560527943083266680664983787425523532765867226754892986973915975847016 : Int) * 1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 + (22078844604722674645313336038031509604384275123994905115162744484723743108286405482946304604560238204959004562900003672395124507687889573 : Int) * 266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465) * (18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408 : Int) = (-1051468640705293990028734550648599816090033906485999232019030803455689829106806487088868540270727222227177373465917063956519117699701935511453196105248193555 : Int) * 266673833793994298290040011132760243728156233535803796818201363433885750040784323511485269563150539379839252878804571606049401599896465 * 1185779420948342030703210987829830427902160048026824509626649001860514185109419834125443656866267455911185854467952977881592356688032871807278657608110571520 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) = N3.frac (-1051468640705293990028734550648599816090033906485999232019030803455689829106806487088868540270727222227177373465917063956519117699701935511453196105248193555) (18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1037989949270 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1051468640705293990028734550648599816090033906485999232019030803455689829106806487088868540270727222227177373465917063956519117699701935511453196105248193555 : Int) * 1037989949270 + (1 : Int) * 18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408) * (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) = (-5257343203438506655819642408613275644647544419263551093541696167493606620337912149649096672374079264045239127935447485835597355925842359108734110254675504223 : Int) * 18261003082604467272829449212579388589693264739613097448250394628651918450685065445531832315740518821032262158806475859376522292995706225832091327164902801408 * 1037989949270 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) / q11EdgeS005G033082P02LogDown)) = N3.frac (-5257343203438506655819642408613275644647544419263551093541696167493606620337912149649096672374079264045239127935447485835597355925842359108734110254675504223) (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5257343203438506655819642408613275644647544419263551093541696167493606620337912149649096672374079264045239127935447485835597355925842359108734110254675504223 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040) * (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Int) = (-6536975594325760792771196871607882953837883546658247655759738918191092570010546637570930829468938298942932834964529269544785009996511340342799727179397835298637822130743343 : Int) * 91305015413022336364147246062896942948466323698065487241251973143259592253425327227659161578702594105161310794032379296882611464978531129160456635824514007040 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) / q11EdgeS005G033082P02LogDown)) + ((q11EdgeS005G033082P02LogK : Rat) * L2.lo)) = N3.frac (-6536975594325760792771196871607882953837883546658247655759738918191092570010546637570930829468938298942932834964529269544785009996511340342799727179397835298637822130743343) (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-825433269324 : Int) * 8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 ≤ (-6536975594334149626562498353729354136426940144280756132835039377345042631825087015148327418739443118688190957415845827583100425002509976902692730254089511335773943559788497 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-6536975594334149626562498353729354136426940144280756132835039377345042631825087015148327418739443118688190957415845827583100425002509976902692730254089511335773943559788497 : Int) * 1099511627776 < ((-825433269324 : Int)+1) * 8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogK : Rat) * L2.hi))) = N3.frac (-825433269324) 1099511627776 := root129_rdn_cert (-825433269324 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-825433269322 : Int)-1) * 8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 < (-6536975594325760792771196871607882953837883546658247655759738918191092570010546637570930829468938298942932834964529269544785009996511340342799727179397835298637822130743343 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-6536975594325760792771196871607882953837883546658247655759738918191092570010546637570930829468938298942932834964529269544785009996511340342799727179397835298637822130743343 : Int) * 1099511627776 ≤ (-825433269322 : Int) * 8707524815847619663634037596025175375792152757460163807034680666280707574217350695386806638593921099201327399638402871788273951051571953693433440763904000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) / q11EdgeS005G033082P02LogDown)) + ((q11EdgeS005G033082P02LogK : Rat) * L2.lo))) = N3.frac (-825433269322) 1099511627776 := root129_rup_cert (-825433269322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P02LogPositive.lo = N3.frac (-206358317331) (274877906944) := by simp only [q11EdgeS005G033082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P02LogPositive.hi = N3.frac (-412716634661) (549755813888) := by simp only [q11EdgeS005G033082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-825433269324 : Int) * 274877906944 = (-206358317331 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogK : Rat) * L2.hi))) = q11EdgeS005G033082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-825433269322 : Int) * 549755813888 = (-412716634661 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P02LogY * q11EdgeS005G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P02LogY) * q11EdgeS005G033082P02LogP6) / ((1 : Rat) - (q11EdgeS005G033082P02LogY ^ 2))))) + ((q11EdgeS005G033082P02LogUp - q11EdgeS005G033082P02LogDown) / q11EdgeS005G033082P02LogDown)) + ((q11EdgeS005G033082P02LogK : Rat) * L2.lo))) = q11EdgeS005G033082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P02LogValue : QI := ⟨((-206358317331 : Rat) / 274877906944), ((-412716634661 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082P02LogValue_exact : logI q11EdgeS005G033082P02LogArgument = q11EdgeS005G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P02LogArgument q11EdgeS005G033082P02LogK q11EdgeS005G033082P02LogPositive q11EdgeS005G033082P02LogValue q11EdgeS005G033082P02LogK_exact q11EdgeS005G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02LogArgument = N3.frac (18529572731745575932404252402283748901319219481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (18529572731745575932404252402283748901319219481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P02LogPositive.lo = N3.frac (-206358317331) (274877906944) := by simp only [q11EdgeS005G033082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P02LogPositive.hi = N3.frac (-412716634661) (549755813888) := by simp only [q11EdgeS005G033082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P02LogValue.lo = N3.frac (-206358317331) (274877906944) := by simp only [q11EdgeS005G033082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P02LogValue.hi = N3.frac (-412716634661) (549755813888) := by simp only [q11EdgeS005G033082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-206358317331 : Int) * 274877906944 = (-206358317331 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P02LogPositive.lo = q11EdgeS005G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-412716634661 : Int) * 549755813888 = (-412716634661 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P02LogPositive.hi = q11EdgeS005G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P02AtanMagnitude : Rat := ((116041363302452211981691 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P02AtanReduced : Rat := ((71161609977950000000000 : Rat) / 116041363302452211981691)
def q11EdgeS005G033082P02AtanRatio : Rat := ((26281856653447788018309 : Rat) / 303244336582854423963382)
def q11EdgeS005G033082P02AtanDown : Rat := ((47646738131 : Rat) / 549755813888)
def q11EdgeS005G033082P02AtanUp : Rat := ((95293476263 : Rat) / 1099511627776)
def q11EdgeS005G033082P02AtanIndex : Nat := 2
theorem q11EdgeS005G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P02AtanArgument = q11EdgeS005G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P02AtanArgument = N3.frac (-116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-116041363302452211981691 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P02AtanArgument) = N3.frac (116041363302452211981691) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-116041363302452211981691) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082P02AtanMagnitude = N3.frac (116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116041363302452211981691 : Int) * 71161609977950000000000 = (116041363302452211981691 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P02AtanArgument) = q11EdgeS005G033082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P02AtanMagnitude = q11EdgeS005G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P02AtanMagnitude = N3.frac (116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (116041363302452211981691 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (116041363302452211981691 : Int) = (71161609977950000000000 : Int) * 1 * (116041363302452211981691 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P02AtanMagnitude) = N3.frac (71161609977950000000000) (116041363302452211981691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P02AtanReduced = N3.frac (71161609977950000000000) (116041363302452211981691) := by simp only [q11EdgeS005G033082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 116041363302452211981691 = (71161609977950000000000 : Int) * 116041363302452211981691 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P02AtanMagnitude) = q11EdgeS005G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P02AtanIndex_exact : atIdx q11EdgeS005G033082P02AtanReduced = q11EdgeS005G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P02AtanReduced = N3.frac (71161609977950000000000) (116041363302452211981691) := by simp only [q11EdgeS005G033082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (116041363302452211981691 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 116041363302452211981691 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (116041363302452211981691 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 116041363302452211981691 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (116041363302452211981691 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (71161609977950000000000 : Int) * 8 < (5 : Int) * 116041363302452211981691 := by decide +kernel
  have hBridge37 : q11EdgeS005G033082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G033082P02AtanIndex]
theorem q11EdgeS005G033082P02AtanRatio_exact : (q11EdgeS005G033082P02AtanReduced - (q11EdgeS005G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P02AtanReduced * ((q11EdgeS005G033082P02AtanIndex : Rat) / 4)) = q11EdgeS005G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P02AtanReduced = N3.frac (71161609977950000000000) (116041363302452211981691) := by simp only [q11EdgeS005G033082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G033082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G033082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (232082726604904423963382 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 2 - (1 : Int) * 116041363302452211981691) * (232082726604904423963382 : Int) = (26281856653447788018309 : Int) * 116041363302452211981691 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P02AtanReduced - ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (26281856653447788018309) (232082726604904423963382) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (116041363302452211981691 : Int) = (35580804988975000000000 : Int) * 116041363302452211981691 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P02AtanReduced * ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (35580804988975000000000) (116041363302452211981691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 116041363302452211981691 + (35580804988975000000000 : Int) * 1) * (116041363302452211981691 : Int) = (151622168291427211981691 : Int) * 1 * 116041363302452211981691 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P02AtanReduced * ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (151622168291427211981691) (116041363302452211981691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (232082726604904423963382 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (116041363302452211981691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (303244336582854423963382 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151622168291427211981691 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (26281856653447788018309 : Int) * 116041363302452211981691 * (303244336582854423963382 : Int) = (26281856653447788018309 : Int) * 232082726604904423963382 * (151622168291427211981691 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P02AtanReduced - ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P02AtanReduced * ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26281856653447788018309) (303244336582854423963382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P02AtanRatio = N3.frac (26281856653447788018309) (303244336582854423963382) := by simp only [q11EdgeS005G033082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (303244336582854423963382 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (303244336582854423963382 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (26281856653447788018309 : Int) * 303244336582854423963382 = (26281856653447788018309 : Int) * 303244336582854423963382 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P02AtanReduced - ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P02AtanReduced * ((q11EdgeS005G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P02AtanDown_exact : rdn q11EdgeS005G033082P02AtanRatio = q11EdgeS005G033082P02AtanDown := by
  have hBridge1 : q11EdgeS005G033082P02AtanRatio = N3.frac (26281856653447788018309) (303244336582854423963382) := by simp only [q11EdgeS005G033082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (303244336582854423963382 : Nat) := by decide +kernel
  have hInt3 : (95293476262 : Int) * 303244336582854423963382 ≤ (26281856653447788018309 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (26281856653447788018309 : Int) * 1099511627776 < ((95293476262 : Int)+1) * 303244336582854423963382 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P02AtanRatio) = N3.frac (95293476262) 1099511627776 := root129_rdn_cert (95293476262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95293476262 : Int) * 549755813888 = (47646738131 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P02AtanRatio) = q11EdgeS005G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P02AtanUp_exact : rup q11EdgeS005G033082P02AtanRatio = q11EdgeS005G033082P02AtanUp := by
  have hBridge1 : q11EdgeS005G033082P02AtanRatio = N3.frac (26281856653447788018309) (303244336582854423963382) := by simp only [q11EdgeS005G033082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (303244336582854423963382 : Nat) := by decide +kernel
  have hInt3 : ((95293476263 : Int)-1) * 303244336582854423963382 < (26281856653447788018309 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (26281856653447788018309 : Int) * 1099511627776 ≤ (95293476263 : Int) * 303244336582854423963382 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P02AtanRatio) = N3.frac (95293476263) 1099511627776 := root129_rup_cert (95293476263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P02AtanUp = N3.frac (95293476263) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95293476263 : Int) * 1099511627776 = (95293476263 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P02AtanRatio) = q11EdgeS005G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P02AtanH0 : Rat := ((8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G033082P02AtanH1 : Rat := ((9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G033082P02AtanH2 : Rat := ((19029588796688927524415431589210208794862146478769372218706021855753234717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G033082P02AtanH3 : Rat := ((8990534112636184838855666768988735740563471580719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G033082P02AtanH4 : Rat := ((3304114099049513426083535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P02AtanP1 : Rat := ((2270211654524089373161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G033082P02AtanP2 : Rat := ((5153860956337003321649983707648289907131921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G033082P02AtanP3 : Rat := ((11700355208872933850212115583525991501928719708489705380223772281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G033082P02AtanP4 : Rat := ((26562282757254970459101892296572402242641359583909647527736145302911408754660097150241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G033082P02AtanP5 : Rat := ((60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G033082P02AtanP6 : Rat := ((136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G033082P02AtanH6_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 6 0 = q11EdgeS005G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P02AtanH5_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 5 1 = q11EdgeS005G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2270211654524089373161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH6)) = q11EdgeS005G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 5 0 q11EdgeS005G033082P02AtanH6 q11EdgeS005G033082P02AtanH5 q11EdgeS005G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_592760bea5deb4d2 : q11EdgeS005G033082P02AtanH4 = N3.frac (3304114099049513426083535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanH4_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 4 2 = q11EdgeS005G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH4 = N3.frac (3304114099049513426083535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_592760bea5deb4d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2270211654524089373161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2270211654524089373161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH5) = N3.frac (-2270211654524089373161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2270211654524089373161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304114099049513426083535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH5)) = N3.frac (3304114099049513426083535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304114099049513426083535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304114099049513426083535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH5)) = q11EdgeS005G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 4 1 q11EdgeS005G033082P02AtanH5 q11EdgeS005G033082P02AtanH4 q11EdgeS005G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29ba477623dfc5d9 : q11EdgeS005G033082P02AtanH3 = N3.frac (8990534112636184838855666768988735740563471580719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanH3_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 3 3 = q11EdgeS005G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH3 = N3.frac (8990534112636184838855666768988735740563471580719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29ba477623dfc5d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH4 = N3.frac (3304114099049513426083535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_592760bea5deb4d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2270211654524089373161 : Int) * (3304114099049513426083535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7501038335539566789947590491895063365373004135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH4) = N3.frac (-7501038335539566789947590491895063365373004135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7501038335539566789947590491895063365373004135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8990534112636184838855666768988735740563471580719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH4)) = N3.frac (8990534112636184838855666768988735740563471580719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8990534112636184838855666768988735740563471580719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8990534112636184838855666768988735740563471580719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH4)) = q11EdgeS005G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 3 2 q11EdgeS005G033082P02AtanH4 q11EdgeS005G033082P02AtanH3 q11EdgeS005G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bc71bc223aa15f4 : q11EdgeS005G033082P02AtanH2 = N3.frac (19029588796688927524415431589210208794862146478769372218706021855753234717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanH2_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 2 4 = q11EdgeS005G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH2 = N3.frac (19029588796688927524415431589210208794862146478769372218706021855753234717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bc71bc223aa15f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH3 = N3.frac (8990534112636184838855666768988735740563471580719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29ba477623dfc5d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2270211654524089373161 : Int) * (8990534112636184838855666768988735740563471580719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20410415322903058870742332204341151866465518417387862440899058523682759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH3) = N3.frac (-20410415322903058870742332204341151866465518417387862440899058523682759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20410415322903058870742332204341151866465518417387862440899058523682759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19029588796688927524415431589210208794862146478769372218706021855753234717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH3)) = N3.frac (19029588796688927524415431589210208794862146478769372218706021855753234717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19029588796688927524415431589210208794862146478769372218706021855753234717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19029588796688927524415431589210208794862146478769372218706021855753234717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH3)) = q11EdgeS005G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 2 3 q11EdgeS005G033082P02AtanH3 q11EdgeS005G033082P02AtanH2 q11EdgeS005G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f8d90ac6aafbb5e : q11EdgeS005G033082P02AtanH1 = N3.frac (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanH1_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 1 5 = q11EdgeS005G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH1 = N3.frac (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f8d90ac6aafbb5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH2 = N3.frac (19029588796688927524415431589210208794862146478769372218706021855753234717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3bc71bc223aa15f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2270211654524089373161 : Int) * (19029588796688927524415431589210208794862146478769372218706021855753234717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-43201194267044245142657570629844999726413796637918523974635451297696827195648470662330633230437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH2) = N3.frac (-43201194267044245142657570629844999726413796637918523974635451297696827195648470662330633230437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-43201194267044245142657570629844999726413796637918523974635451297696827195648470662330633230437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH2)) = N3.frac (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH2)) = q11EdgeS005G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 1 4 q11EdgeS005G033082P02AtanH2 q11EdgeS005G033082P02AtanH1 q11EdgeS005G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ab7182dbd5f9240 : q11EdgeS005G033082P02AtanH0 = N3.frac (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanH0_exact : hsum (-q11EdgeS005G033082P02AtanDown ^ 2) 0 6 = q11EdgeS005G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge8 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (-2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P02AtanH0 = N3.frac (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ab7182dbd5f9240
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P02AtanH1 = N3.frac (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f8d90ac6aafbb5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2270211654524089373161 : Int) * (9593771565454249290663006767752313954828756997588385965434868677743958576228725885886580344940443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-21779892018736054269473134543799578632721884639752679837743169639492395325938885037581651806187125944244421929747650323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH1) = N3.frac (-21779892018736054269473134543799578632721884639752679837743169639492395325938885037581651806187125944244421929747650323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-21779892018736054269473134543799578632721884639752679837743169639492395325938885037581651806187125944244421929747650323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH1)) = N3.frac (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P02AtanDown ^ 2)) * q11EdgeS005G033082P02AtanH1)) = q11EdgeS005G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P02AtanDown ^ 2) 0 5 q11EdgeS005G033082P02AtanH1 q11EdgeS005G033082P02AtanH0 q11EdgeS005G033082P02AtanH1_exact hBridge33
theorem q11EdgeS005G033082P02AtanP0_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b5e97a6178caa49 : q11EdgeS005G033082P02AtanP1 = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP1_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP1 = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b5e97a6178caa49
  have hBridge2 : q11EdgeS005G033082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP0 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2270211654524089373161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2270211654524089373161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP0 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 0 q11EdgeS005G033082P02AtanP0 q11EdgeS005G033082P02AtanP1 q11EdgeS005G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5a2304b90014a7b : q11EdgeS005G033082P02AtanP2 = N3.frac (5153860956337003321649983707648289907131921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP2_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP2 = N3.frac (5153860956337003321649983707648289907131921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5a2304b90014a7b
  have hBridge2 : q11EdgeS005G033082P02AtanP1 = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b5e97a6178caa49
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2270211654524089373161 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5153860956337003321649983707648289907131921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP1 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (5153860956337003321649983707648289907131921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5153860956337003321649983707648289907131921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5153860956337003321649983707648289907131921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP1 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 1 q11EdgeS005G033082P02AtanP1 q11EdgeS005G033082P02AtanP2 q11EdgeS005G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_17242db23754c00c : q11EdgeS005G033082P02AtanP3 = N3.frac (11700355208872933850212115583525991501928719708489705380223772281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP3_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP3 = N3.frac (11700355208872933850212115583525991501928719708489705380223772281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17242db23754c00c
  have hBridge2 : q11EdgeS005G033082P02AtanP2 = N3.frac (5153860956337003321649983707648289907131921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5a2304b90014a7b
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5153860956337003321649983707648289907131921 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11700355208872933850212115583525991501928719708489705380223772281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP2 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (11700355208872933850212115583525991501928719708489705380223772281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11700355208872933850212115583525991501928719708489705380223772281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11700355208872933850212115583525991501928719708489705380223772281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP2 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 2 q11EdgeS005G033082P02AtanP2 q11EdgeS005G033082P02AtanP3 q11EdgeS005G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a78c74b2e1338fdd : q11EdgeS005G033082P02AtanP4 = N3.frac (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP4_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP4 = N3.frac (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a78c74b2e1338fdd
  have hBridge2 : q11EdgeS005G033082P02AtanP3 = N3.frac (11700355208872933850212115583525991501928719708489705380223772281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17242db23754c00c
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11700355208872933850212115583525991501928719708489705380223772281 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP3 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP3 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 3 q11EdgeS005G033082P02AtanP3 q11EdgeS005G033082P02AtanP4 q11EdgeS005G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a3c9e412ec170bc : q11EdgeS005G033082P02AtanP5 = N3.frac (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP5_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP5 = N3.frac (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a3c9e412ec170bc
  have hBridge2 : q11EdgeS005G033082P02AtanP4 = N3.frac (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a78c74b2e1338fdd
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26562282757254970459101892296572402242641359583909647527736145302911408754660097150241 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP4 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP4 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 4 q11EdgeS005G033082P02AtanP4 q11EdgeS005G033082P02AtanP5 q11EdgeS005G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abd6359dd28cfd68 : q11EdgeS005G033082P02AtanP6 = N3.frac (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanP6_exact : (q11EdgeS005G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P02AtanP6 = N3.frac (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abd6359dd28cfd68
  have hBridge2 : q11EdgeS005G033082P02AtanP5 = N3.frac (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a3c9e412ec170bc
  have hBridge3 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47646738131 : Int) * (47646738131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2270211654524089373161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P02AtanDown ^ 2) = (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanDown) := pow_two q11EdgeS005G033082P02AtanDown
  have hBridge10 : (q11EdgeS005G033082P02AtanDown ^ 2) = N3.frac (2270211654524089373161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60302003886284497105653842458093774946759715269994133469762892258178530037592234041794565061703168130081801 : Int) * (2270211654524089373161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P02AtanP5 * (q11EdgeS005G033082P02AtanDown ^ 2)) = N3.frac (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P02AtanP5 * (q11EdgeS005G033082P02AtanDown ^ 2)) = q11EdgeS005G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P02AtanDown ^ 2) 5 q11EdgeS005G033082P02AtanP5 q11EdgeS005G033082P02AtanP6 q11EdgeS005G033082P02AtanP5_exact hBridge19
def q11EdgeS005G033082P02AtanSeries : QI := ⟨((1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269 : Rat) / (45045 * 2 ^ 507)), ((1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G033082P02AtanShifted : QI := ⟨((990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G033082P02AtanPositive : QI := ⟨((367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G033082P02AtanValue : QI := ⟨((-1122266942015 : Rat) / 1099511627776), ((-1122266942013 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fc14ac44276e76dd : q11EdgeS005G033082P02AtanSeries.lo = N3.frac (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daf5c8011846390a : q11EdgeS005G033082P02AtanSeries.hi = N3.frac (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanSeries_exact : atser q11EdgeS005G033082P02AtanRatio = q11EdgeS005G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P02AtanRatio q11EdgeS005G033082P02AtanDown q11EdgeS005G033082P02AtanUp q11EdgeS005G033082P02AtanH0 q11EdgeS005G033082P02AtanP6 q11EdgeS005G033082P02AtanSeries
    q11EdgeS005G033082P02AtanDown_exact q11EdgeS005G033082P02AtanUp_exact q11EdgeS005G033082P02AtanH0_exact q11EdgeS005G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02AtanDown = N3.frac (47646738131) (549755813888) := by simp only [q11EdgeS005G033082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P02AtanUp = N3.frac (95293476263) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P02AtanH0 = N3.frac (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ab7182dbd5f9240
  have hBridge7 : q11EdgeS005G033082P02AtanP6 = N3.frac (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_abd6359dd28cfd68
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (47646738131 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47646738131 : Int) * (8716009002093703655845526798064048218781761095978664773246470375686038864721282540149646032877091766561033401200691865837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (415289398470197328813989162735100623246051566779098997613909068710361883260063483492972678080837807910189740895753626307557324130647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) = N3.frac (415289398470197328813989162735100623246051566779098997613909068710361883260063483492972678080837807910189740895753626307557324130647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47646738131 : Int) * (136898312013799995505899650451658735591900549066465943638625239903578679854818113404607668381625480456357737275851217593743942961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) = N3.frac (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat)) = N3.frac (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((415289398470197328813989162735100623246051566779098997613909068710361883260063483492972678080837807910189740895753626307557324130647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) - ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat))) = N3.frac (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((415289398470197328813989162735100623246051566779098997613909068710361883260063483492972678080837807910189740895753626307557324130647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6522758023097459644078577510634619649325854745965019330179382102532865048797203748024802424173797839421135482038180274806617594130167745891 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1631675748374283908847133886911923625268255953364957065007038783424885215997854011070216470779560363096581741138082015752873206391032197146531073549040283899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) + ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat))) = N3.frac (1631675748374283908847133886911923625268255953364957065007038783424885215997854011070216470779560363096581741138082015752873206391032197146531073549040283899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((95293476263 : Int) * 549755813888 - (47646738131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P02AtanUp - q11EdgeS005G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1631675748374283908847133886911923625268255953364957065007038783424885215997854011070216470779560363096581741138082015752873206391032197146531073549040283899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) + ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P02AtanUp - q11EdgeS005G033082P02AtanDown)) = N3.frac (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P02AtanSeries.lo = N3.frac (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc14ac44276e76dd
  have hBridge52 : q11EdgeS005G033082P02AtanSeries.hi = N3.frac (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daf5c8011846390a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) - ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat))) = q11EdgeS005G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanH0) + ((q11EdgeS005G033082P02AtanDown * q11EdgeS005G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P02AtanUp - q11EdgeS005G033082P02AtanDown)) = q11EdgeS005G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b60d1e032ab97dda : q11EdgeS005G033082P02AtanShifted.lo = N3.frac (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e635d29d79349b5 : q11EdgeS005G033082P02AtanShifted.hi = N3.frac (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanShifted_exact : atanS q11EdgeS005G033082P02AtanReduced = q11EdgeS005G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P02AtanReduced q11EdgeS005G033082P02AtanRatio q11EdgeS005G033082P02AtanIndex q11EdgeS005G033082P02AtanSeries q11EdgeS005G033082P02AtanShifted
    q11EdgeS005G033082P02AtanIndex_exact q11EdgeS005G033082P02AtanRatio_exact q11EdgeS005G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P02AtanSeries.lo = N3.frac (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc14ac44276e76dd
  have hBridge9 : q11EdgeS005G033082P02AtanSeries.hi = N3.frac (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daf5c8011846390a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1631675748374238706134033821516590160726107255450787236833649245840927072879883458315428306157586551215782216719054827283982681801727787286603751486561259269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G033082P02AtanSeries.lo) = N3.frac (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1631675748391449334072839925737922654469431878199239975570557292395887501794524527424603231321347373400841384185066195942370735850056300425885753823896465659 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G033082P02AtanSeries.hi) = N3.frac (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P02AtanShifted.lo = N3.frac (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b60d1e032ab97dda
  have hBridge21 : q11EdgeS005G033082P02AtanShifted.hi = N3.frac (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e635d29d79349b5
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G033082P02AtanSeries.lo) = q11EdgeS005G033082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G033082P02AtanSeries.hi) = q11EdgeS005G033082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3f30141a6de39aa6 : q11EdgeS005G033082P02AtanPositive.lo = N3.frac (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cd0b5bb47a536a5 : q11EdgeS005G033082P02AtanPositive.hi = N3.frac (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P02AtanPositive_exact : atanP q11EdgeS005G033082P02AtanMagnitude = q11EdgeS005G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P02AtanMagnitude q11EdgeS005G033082P02AtanReduced q11EdgeS005G033082P02AtanShifted q11EdgeS005G033082P02AtanPositive
    q11EdgeS005G033082P02AtanReduced_exact q11EdgeS005G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02AtanMagnitude = N3.frac (116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (116041363302452211981691 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P02AtanShifted.lo = N3.frac (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b60d1e032ab97dda
  have hBridge24 : q11EdgeS005G033082P02AtanShifted.hi = N3.frac (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e635d29d79349b5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (198027956695683632102104069841494652230412913676630384227659151930321134536181237918347329117193101944107530691728735895604110224329308494865598681593807271198004156929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P02AtanShifted.hi) = N3.frac (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (990139783476776827125274102025321871773347921103905263115911814892393780538109458487106281209733454195079991750427930327599184386550199062471904118643588266976810536537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P02AtanShifted.lo) = N3.frac (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P02AtanPositive.lo = N3.frac (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f30141a6de39aa6
  have hBridge46 : q11EdgeS005G033082P02AtanPositive.hi = N3.frac (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cd0b5bb47a536a5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P02AtanShifted.hi) = q11EdgeS005G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P02AtanShifted.lo) = q11EdgeS005G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P02AtanValue_exact : atanI q11EdgeS005G033082P02AtanArgument = q11EdgeS005G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P02AtanArgument q11EdgeS005G033082P02AtanMagnitude q11EdgeS005G033082P02AtanPositive q11EdgeS005G033082P02AtanValue
    q11EdgeS005G033082P02AtanMagnitude_exact q11EdgeS005G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02AtanArgument = N3.frac (-116041363302452211981691) (71161609977950000000000) := by simp only [q11EdgeS005G033082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-116041363302452211981691 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P02AtanPositive.lo = N3.frac (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f30141a6de39aa6
  have hBridge10 : q11EdgeS005G033082P02AtanPositive.hi = N3.frac (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cd0b5bb47a536a5
  have hBridge11 : (-q11EdgeS005G033082P02AtanPositive.hi) = N3.frac (-1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1122266942015 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28172606257242328615475621592367179851224734614007774984452409077362194125611526824091070153851092987364610148315100001258078573831438172599267719199183422241200043720704 rfl
  have hInt14 : (-1837176253932951802030816421391638493485051111962345488812015632270035672697466601381857478693759176926628416044037800969966741004440409715165897106840987893732236276789771 : Int) * 1099511627776 < ((-1122266942015 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1771752685889751208185600182772857476052078988091190631293316874075596141556133655362394541526084853776083762489941045001307733451429884216160296798176816577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P02AtanPositive.hi)) = N3.frac (-1122266942015) 1099511627776 := root129_rdn_cert (-1122266942015 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P02AtanPositive.lo) = N3.frac (-367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1122266942013 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6582493228127294575118638848678358329907807241808866798876235213067543399235643404246610910365229366001278443123793057453513502596309225994742326104646446035013124227071 rfl
  have hInt19 : (-367435250786262093727314109549750427284465817132254541502023033779459557704656204772292464527823679098047665255484474417145626481230557115659395751477846638555045641218353 : Int) * 1099511627776 ≤ (-1122266942013 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 353402565201271412785096522024366572850752937299230814456677621417524123737113393033050511425621959986688396084527435943059648902455955251757170577370553553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P02AtanPositive.lo)) = N3.frac (-1122266942013) 1099511627776 := root129_rup_cert (-1122266942013 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P02AtanValue.lo = N3.frac (-1122266942015) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P02AtanValue.hi = N3.frac (-1122266942013) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1122266942015 : Int) * 1099511627776 = (-1122266942015 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P02AtanPositive.hi)) = q11EdgeS005G033082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1122266942013 : Int) * 1099511627776 = (-1122266942013 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P02AtanPositive.lo)) = q11EdgeS005G033082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P02 : EV := ⟨⟨((120651252515 : Rat) / 274877906944), ((241302505031 : Rat) / 549755813888)⟩, ⟨((-206358317331 : Rat) / 549755813888), ((-412716634661 : Rat) / 1099511627776)⟩, ⟨((-1122266942015 : Rat) / 1099511627776), ((-1122266942013 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P02AtU_exact : edge q11EdgeS005G033082P02U q11EdgeS005G033082Y = q11EdgeS005G033082P02 := by
  refine q11Edge082_exact q11EdgeS005G033082P02U q11EdgeS005G033082Y q11EdgeS005G033082P02LogArgument q11EdgeS005G033082P02AtanArgument q11EdgeS005G033082P02LogValue q11EdgeS005G033082P02AtanValue q11EdgeS005G033082P02
    q11EdgeS005G033082P02LogArgument_exact q11EdgeS005G033082P02AtanArgument_exact q11EdgeS005G033082P02LogValue_exact q11EdgeS005G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P02U = N3.frac (-116041363302452211981691) (198130364968397742205000) := by simp only [q11EdgeS005G033082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (198130364968397742205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-116041363302452211981691 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P02LogValue.lo = N3.frac (-206358317331) (274877906944) := by simp only [q11EdgeS005G033082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P02LogValue.hi = N3.frac (-412716634661) (549755813888) := by simp only [q11EdgeS005G033082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-206358317331 : Int) * (549755813888 : Int) = (-206358317331 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) = N3.frac (-206358317331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-412716634661 : Int) * (1099511627776 : Int) = (-412716634661 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) = N3.frac (-412716634661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P02AtanValue.lo = N3.frac (-1122266942015) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P02AtanValue.hi = N3.frac (-1122266942013) (1099511627776) := by simp only [q11EdgeS005G033082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-412716634661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1512228262437 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1512228262437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-116041363302452211981691 : Int) * (-1512228262437 : Int) * (217846640098255968330422765486080000 : Int) = (175481029197687964626299773387040967 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (175481029197687964626299773387040967) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-1122266942015 : Int) * (340385375153524950516285571072 : Int) = (-124784878779403215747764453125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.lo) = N3.frac (-124784878779403215747764453125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((175481029197687964626299773387040967 : Int) * 340385375153524950516285571072 + (-124784878779403215747764453125 : Int) * 217846640098255968330422765486080000) * (217846640098255968330422765486080000 : Int) = (95618706778869906547730523387040967 : Int) * 217846640098255968330422765486080000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.lo)) = N3.frac (95618706778869906547730523387040967) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-206358317331 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-756114131219 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-756114131219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-116041363302452211981691 : Int) * (-756114131219 : Int) * (108923320049127984165211382743040000 : Int) = (87740514598902002994801112799511329 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (87740514598902002994801112799511329) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-1122266942013 : Int) * (340385375153524950516285571072 : Int) = (-124784878779180835716583359375 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.hi) = N3.frac (-124784878779180835716583359375) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((87740514598902002994801112799511329 : Int) * 340385375153524950516285571072 + (-124784878779180835716583359375 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (47809353389564135565494437799511329 : Int) * 108923320049127984165211382743040000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.hi)) = N3.frac (47809353389564135565494437799511329) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt79 : (482605010060 : Int) * 217846640098255968330422765486080000 ≤ (95618706778869906547730523387040967 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (95618706778869906547730523387040967 : Int) * 1099511627776 < ((482605010060 : Int)+1) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.lo))) = N3.frac (482605010060) 1099511627776 := root129_rdn_cert (482605010060 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt83 : ((482605010062 : Int)-1) * 108923320049127984165211382743040000 < (47809353389564135565494437799511329 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (47809353389564135565494437799511329 : Int) * 1099511627776 ≤ (482605010062 : Int) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.hi))) = N3.frac (482605010062) 1099511627776 := root129_rup_cert (482605010062 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P02.g.lo = N3.frac (120651252515) (274877906944) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (482605010060 : Int) * 274877906944 = (120651252515 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.lo))) = q11EdgeS005G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P02.g.hi = N3.frac (241302505031) (549755813888) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (482605010062 : Int) * 549755813888 = (241302505031 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P02AtanValue.hi))) = q11EdgeS005G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P02.l.lo = N3.frac (-206358317331) (549755813888) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-206358317331 : Int) * 549755813888 = (-206358317331 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.lo) = q11EdgeS005G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P02.l.hi = N3.frac (-412716634661) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-412716634661 : Int) * 1099511627776 = (-412716634661 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P02LogValue.hi) = q11EdgeS005G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P02.a.lo = N3.frac (-1122266942015) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1122266942015 : Int) * 1099511627776 = (-1122266942015 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P02AtanValue.lo = q11EdgeS005G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P02.a.hi = N3.frac (-1122266942013) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1122266942013 : Int) * 1099511627776 = (-1122266942013 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P02AtanValue.hi = q11EdgeS005G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P02_exact : edge (q11EdgeS005G033082X - pinnedEdge 2) q11EdgeS005G033082Y = q11EdgeS005G033082P02 := by
  rw [q11EdgeS005G033082P02U_exact]
  exact q11EdgeS005G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
