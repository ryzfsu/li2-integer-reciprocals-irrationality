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

def q11EdgeS005G033082F00U : Rat := ((82089001665945530223309 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082F00LogArgument : Rat := ((11802578929165481035863137173022160767406909481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082F00AtanArgument : Rat := ((82089001665945530223309 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082F00U_exact : q11EdgeS005G033082X + frequencyEdge 0 = q11EdgeS005G033082F00U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 2 + (1 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (82089001665945530223309 : Int) * 198130364968397742205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X + frequencyEdge 0) = N3.frac (82089001665945530223309) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082F00U = N3.frac (82089001665945530223309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (82089001665945530223309 : Int) * 198130364968397742205000 = (82089001665945530223309 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X + frequencyEdge 0) = q11EdgeS005G033082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082F00LogArgument_exact : q11EdgeS005G033082F00U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082F00LogArgument := by
  have hBridge1 : q11EdgeS005G033082F00U = N3.frac (82089001665945530223309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (82089001665945530223309 : Int) * (82089001665945530223309 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (6738604194511608036376934673022160767406909481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00U * q11EdgeS005G033082F00U) = N3.frac (6738604194511608036376934673022160767406909481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00U ^ 2) = (q11EdgeS005G033082F00U * q11EdgeS005G033082F00U) := pow_two q11EdgeS005G033082F00U
  have hBridge8 : (q11EdgeS005G033082F00U ^ 2) = N3.frac (6738604194511608036376934673022160767406909481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6738604194511608036376934673022160767406909481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082F00U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082F00LogArgument = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 = (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082F00U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082F00AtanArgument_exact : q11EdgeS005G033082F00U / q11EdgeS005G033082Y = q11EdgeS005G033082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G033082F00U = N3.frac (82089001665945530223309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (82089001665945530223309 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (82089001665945530223309 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00U / q11EdgeS005G033082Y) = N3.frac (82089001665945530223309) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082F00AtanArgument = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82089001665945530223309 : Int) * 71161609977950000000000 = (82089001665945530223309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F00U / q11EdgeS005G033082Y) = q11EdgeS005G033082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082F00LogK : Int := -2
def q11EdgeS005G033082F00LogDown : Rat := ((1322314171115 : Rat) / 1099511627776)
def q11EdgeS005G033082F00LogUp : Rat := ((330578542779 : Rat) / 274877906944)
def q11EdgeS005G033082F00LogY : Rat := ((222802543339 : Rat) / 2421825798891)
theorem q11EdgeS005G033082F00LogK_exact : logRed q11EdgeS005G033082F00LogArgument = q11EdgeS005G033082F00LogK := by
  have hBridge1 : q11EdgeS005G033082F00LogArgument = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13320361978091395513628987943937372241348928921 : Int) * 11802578929165481035863137173022160767406909481 + (-4004892482048126367242834234142298612279555286 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082F00LogArgument.num = (11802578929165481035863137173022160767406909481 : Int) ∧ q11EdgeS005G033082F00LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (13320361978091395513628987943937372241348928921) (-4004892482048126367242834234142298612279555286) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 11802578929165481035863137173022160767406909481 := by decide +kernel
  have hInt6 : (11802578929165481035863137173022160767406909481 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11802578929165481035863137173022160767406909481 = 153 := N3.log2 hInt5 hInt6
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
  have hInt22 : (11802578929165481035863137173022160767406909481 : Int) * 2 * (19627820761255245628751906173870819131012500000 : Int) = (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082F00LogArgument / pow2z (-1 : Int)) = N3.frac (11802578929165481035863137173022160767406909481) (19627820761255245628751906173870819131012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (11802578929165481035863137173022160767406909481 : Int) * 3 ≤ (4 : Int) * 19627820761255245628751906173870819131012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082F00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (19627820761255245628751906173870819131012500000 : Int) := by decide +kernel
  have hInt45 : 0 < (3 : Int) := by decide +kernel
  have hInt46 : (11802578929165481035863137173022160767406909481 : Int) * 3 < (2 : Int) * 19627820761255245628751906173870819131012500000 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F00LogArgument / pow2z (-1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (153 : Int) - 154 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11802578929165481035863137173022160767406909481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS005G033082F00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G033082F00LogDown_exact : rdn (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK) = q11EdgeS005G033082F00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G033082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G033082F00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082F00LogArgument = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11802578929165481035863137173022160767406909481 : Int) * 4 * (9813910380627622814375953086935409565506250000 : Int) = (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK) = N3.frac (11802578929165481035863137173022160767406909481) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt18 : (1322314171115 : Int) * 9813910380627622814375953086935409565506250000 ≤ (11802578929165481035863137173022160767406909481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (11802578929165481035863137173022160767406909481 : Int) * 1099511627776 < ((1322314171115 : Int)+1) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK)) = N3.frac (1322314171115) 1099511627776 := root129_rdn_cert (1322314171115 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082F00LogDown = N3.frac (1322314171115) (1099511627776) := by simp only [q11EdgeS005G033082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1322314171115 : Int) * 1099511627776 = (1322314171115 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK)) = q11EdgeS005G033082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082F00LogUp_exact : rup (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK) = q11EdgeS005G033082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G033082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G033082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G033082F00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082F00LogArgument = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11802578929165481035863137173022160767406909481 : Int) * 4 * (9813910380627622814375953086935409565506250000 : Int) = (11802578929165481035863137173022160767406909481 : Int) * 39255641522510491257503812347741638262025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK) = N3.frac (11802578929165481035863137173022160767406909481) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt25 : ((1322314171116 : Int)-1) * 9813910380627622814375953086935409565506250000 < (11802578929165481035863137173022160767406909481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (11802578929165481035863137173022160767406909481 : Int) * 1099511627776 ≤ (1322314171116 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK)) = N3.frac (1322314171116) 1099511627776 := root129_rup_cert (1322314171116 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082F00LogUp = N3.frac (330578542779) (274877906944) := by simp only [q11EdgeS005G033082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1322314171116 : Int) * 274877906944 = (330578542779 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082F00LogArgument / pow2z q11EdgeS005G033082F00LogK)) = q11EdgeS005G033082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082F00LogY_exact : logCoordinate q11EdgeS005G033082F00LogDown = q11EdgeS005G033082F00LogY := by
  have hBridge1 : q11EdgeS005G033082F00LogDown = N3.frac (1322314171115) (1099511627776) := by simp only [q11EdgeS005G033082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1322314171115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (222802543339 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082F00LogDown - (1 : Rat)) = N3.frac (222802543339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1322314171115 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2421825798891 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082F00LogDown + (1 : Rat)) = N3.frac (2421825798891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (222802543339 : Int) * 1099511627776 * (2421825798891 : Int) = (222802543339 : Int) * 1099511627776 * (2421825798891 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082F00LogDown - (1 : Rat)) / (q11EdgeS005G033082F00LogDown + (1 : Rat))) = N3.frac (222802543339) (2421825798891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082F00LogDown = ((q11EdgeS005G033082F00LogDown - (1 : Rat)) / (q11EdgeS005G033082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082F00LogDown = N3.frac (222802543339) (2421825798891) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (222802543339 : Int) * 2421825798891 = (222802543339 : Int) * 2421825798891 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082F00LogDown = q11EdgeS005G033082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082F00LogH0 : Rat := ((893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924 : Rat) / 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795)
def q11EdgeS005G033082F00LogH1 : Rat := ((50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049 : Rat) / 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195)
def q11EdgeS005G033082F00LogH2 : Rat := ((5210288412047410809787059140461091211184478286767915076027495108530343766304 : Rat) / 25893865179114132406915292104498365333312480238359126524761798443334457954595)
def q11EdgeS005G033082F00LogH3 : Rat := ((126973240522458299500682311343172281088403797285037 : Rat) / 882960093547262498060570707606893393128226504836799)
def q11EdgeS005G033082F00LogH4 : Rat := ((2406089294880713959427740 : Rat) / 21505880733971444715042897)
def q11EdgeS005G033082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F00LogP1 : Rat := ((49640973318326973268921 : Rat) / 5865240200174030376829881)
def q11EdgeS005G033082F00LogP2 : Rat := ((2464226231990850471760520110818344884584504241 : Rat) / 34401042605737499924437819776891950381619214474161)
def q11EdgeS005G033082F00LogP3 : Rat := ((122326588632579222395226618191450313819086599947066215450541957993961 : Rat) / 201770378019071161612326951463623625973863482376824362530611416441567204841)
def q11EdgeS005G033082F00LogP4 : Rat := ((6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081 : Rat) / 1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921)
def q11EdgeS005G033082F00LogP5 : Rat := ((301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601 : Rat) / 6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401)
def q11EdgeS005G033082F00LogP6 : Rat := ((14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521 : Rat) / 40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281)
theorem q11EdgeS005G033082F00LogH6_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 6 0 = q11EdgeS005G033082F00LogH6 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082F00LogH5_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 5 1 = q11EdgeS005G033082F00LogH5 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5865240200174030376829881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH6)) = q11EdgeS005G033082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 5 0 q11EdgeS005G033082F00LogH6 q11EdgeS005G033082F00LogH5 q11EdgeS005G033082F00LogH6_exact hBridge32
theorem q11EdgeS005G033082F00LogH4_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 4 2 = q11EdgeS005G033082F00LogH4 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH4 = N3.frac (2406089294880713959427740) (21505880733971444715042897) := by simp only [q11EdgeS005G033082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64517642201914334145128691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (1 : Int) * (64517642201914334145128691 : Int) = (49640973318326973268921 : Int) * 5865240200174030376829881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH5) = N3.frac (49640973318326973268921) (64517642201914334145128691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64517642201914334145128691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21505880733971444715042897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64517642201914334145128691 + (49640973318326973268921 : Int) * 9) * (21505880733971444715042897 : Int) = (2406089294880713959427740 : Int) * 9 * 64517642201914334145128691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH5)) = N3.frac (2406089294880713959427740) (21505880733971444715042897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21505880733971444715042897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21505880733971444715042897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2406089294880713959427740 : Int) * 21505880733971444715042897 = (2406089294880713959427740 : Int) * 21505880733971444715042897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH5)) = q11EdgeS005G033082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 4 1 q11EdgeS005G033082F00LogH5 q11EdgeS005G033082F00LogH4 q11EdgeS005G033082F00LogH5_exact hBridge32
theorem q11EdgeS005G033082F00LogH3_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 3 3 = q11EdgeS005G033082F00LogH3 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH3 = N3.frac (126973240522458299500682311343172281088403797285037) (882960093547262498060570707606893393128226504836799) := by simp only [q11EdgeS005G033082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH4 = N3.frac (2406089294880713959427740) (21505880733971444715042897) := by simp only [q11EdgeS005G033082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21505880733971444715042897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (126137156221037499722938672515270484732603786405257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (2406089294880713959427740 : Int) * (126137156221037499722938672515270484732603786405257 : Int) = (119440614488685682534805546843113765114287268540 : Int) * 5865240200174030376829881 * 21505880733971444715042897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH4) = N3.frac (119440614488685682534805546843113765114287268540) (126137156221037499722938672515270484732603786405257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (126137156221037499722938672515270484732603786405257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (882960093547262498060570707606893393128226504836799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 126137156221037499722938672515270484732603786405257 + (119440614488685682534805546843113765114287268540 : Int) * 7) * (882960093547262498060570707606893393128226504836799 : Int) = (126973240522458299500682311343172281088403797285037 : Int) * 7 * 126137156221037499722938672515270484732603786405257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH4)) = N3.frac (126973240522458299500682311343172281088403797285037) (882960093547262498060570707606893393128226504836799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (882960093547262498060570707606893393128226504836799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (882960093547262498060570707606893393128226504836799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126973240522458299500682311343172281088403797285037 : Int) * 882960093547262498060570707606893393128226504836799 = (126973240522458299500682311343172281088403797285037 : Int) * 882960093547262498060570707606893393128226504836799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH4)) = q11EdgeS005G033082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 3 2 q11EdgeS005G033082F00LogH4 q11EdgeS005G033082F00LogH3 q11EdgeS005G033082F00LogH4_exact hBridge32
theorem q11EdgeS005G033082F00LogH2_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 2 4 = q11EdgeS005G033082F00LogH2 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH2 = N3.frac (5210288412047410809787059140461091211184478286767915076027495108530343766304) (25893865179114132406915292104498365333312480238359126524761798443334457954595) := by simp only [q11EdgeS005G033082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH3 = N3.frac (126973240522458299500682311343172281088403797285037) (882960093547262498060570707606893393128226504836799) := by simp only [q11EdgeS005G033082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (882960093547262498060570707606893393128226504836799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5178773035822826481383058420899673066662496047671825304952359688666891590919 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (126973240522458299500682311343172281088403797285037 : Int) * (5178773035822826481383058420899673066662496047671825304952359688666891590919 : Int) = (6303075244916865680800143912283628904396447819217954215027083972690435077 : Int) * 5865240200174030376829881 * 882960093547262498060570707606893393128226504836799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH3) = N3.frac (6303075244916865680800143912283628904396447819217954215027083972690435077) (5178773035822826481383058420899673066662496047671825304952359688666891590919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5178773035822826481383058420899673066662496047671825304952359688666891590919 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25893865179114132406915292104498365333312480238359126524761798443334457954595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5178773035822826481383058420899673066662496047671825304952359688666891590919 + (6303075244916865680800143912283628904396447819217954215027083972690435077 : Int) * 5) * (25893865179114132406915292104498365333312480238359126524761798443334457954595 : Int) = (5210288412047410809787059140461091211184478286767915076027495108530343766304 : Int) * 5 * 5178773035822826481383058420899673066662496047671825304952359688666891590919 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH3)) = N3.frac (5210288412047410809787059140461091211184478286767915076027495108530343766304) (25893865179114132406915292104498365333312480238359126524761798443334457954595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25893865179114132406915292104498365333312480238359126524761798443334457954595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25893865179114132406915292104498365333312480238359126524761798443334457954595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5210288412047410809787059140461091211184478286767915076027495108530343766304 : Int) * 25893865179114132406915292104498365333312480238359126524761798443334457954595 = (5210288412047410809787059140461091211184478286767915076027495108530343766304 : Int) * 25893865179114132406915292104498365333312480238359126524761798443334457954595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH3)) = q11EdgeS005G033082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 2 3 q11EdgeS005G033082F00LogH3 q11EdgeS005G033082F00LogH2 q11EdgeS005G033082F00LogH3_exact hBridge32
theorem q11EdgeS005G033082F00LogH1_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 1 5 = q11EdgeS005G033082F00LogH1 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH1 = N3.frac (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049) (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195) := by simp only [q11EdgeS005G033082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH2 = N3.frac (5210288412047410809787059140461091211184478286767915076027495108530343766304) (25893865179114132406915292104498365333312480238359126524761798443334457954595) := by simp only [q11EdgeS005G033082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25893865179114132406915292104498365333312480238359126524761798443334457954595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (5210288412047410809787059140461091211184478286767915076027495108530343766304 : Int) * (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) = (258643788043233734793732524164227309498652705297728156769371276968998737414975995650060293770237984 : Int) * 5865240200174030376829881 * 25893865179114132406915292104498365333312480238359126524761798443334457954595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH2) = N3.frac (258643788043233734793732524164227309498652705297728156769371276968998737414975995650060293770237984) (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 + (258643788043233734793732524164227309498652705297728156769371276968998737414975995650060293770237984 : Int) * 3) * (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) = (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049 : Int) * 3 * 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH2)) = N3.frac (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049) (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049 : Int) * 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 = (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049 : Int) * 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH2)) = q11EdgeS005G033082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 1 4 q11EdgeS005G033082F00LogH2 q11EdgeS005G033082F00LogH1 q11EdgeS005G033082F00LogH2_exact hBridge32
theorem q11EdgeS005G033082F00LogH0_exact : hsum (q11EdgeS005G033082F00LogY ^ 2) 0 6 = q11EdgeS005G033082F00LogH0 := by
  have hBridge1 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge8 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082F00LogH0 = N3.frac (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924) (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795) := by simp only [q11EdgeS005G033082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082F00LogH1 = N3.frac (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049) (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195) := by simp only [q11EdgeS005G033082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (49640973318326973268921 : Int) * (50883223450185476700082297785645587905601889236312553194258737436625086808590284390499127653615989049 : Int) * (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) = (2525892737641126604924640862101747701443104383938038361516284135653868129943783625326519249266349798443290883107384068046129 : Int) * 5865240200174030376829881 * 151873738986426728895865695784444081788309709593044475112468098478968264213525925184547202079537253195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH1) = N3.frac (2525892737641126604924640862101747701443104383938038361516284135653868129943783625326519249266349798443290883107384068046129) (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 + (2525892737641126604924640862101747701443104383938038361516284135653868129943783625326519249266349798443290883107384068046129 : Int) * 1) * (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) = (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924 : Int) * 1 * 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH1)) = N3.frac (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924) (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924 : Int) * 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 = (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924 : Int) * 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082F00LogY ^ 2) * q11EdgeS005G033082F00LogH1)) = q11EdgeS005G033082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 0 5 q11EdgeS005G033082F00LogH1 q11EdgeS005G033082F00LogH0 q11EdgeS005G033082F00LogH1_exact hBridge32
theorem q11EdgeS005G033082F00LogP0_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F00LogP0 := by
  have hBridge1 : q11EdgeS005G033082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082F00LogP1_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F00LogP1 := by
  have hBridge1 : q11EdgeS005G033082F00LogP1 = N3.frac (49640973318326973268921) (5865240200174030376829881) := by simp only [q11EdgeS005G033082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (49640973318326973268921 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 1 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP0 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49640973318326973268921 : Int) * 5865240200174030376829881 = (49640973318326973268921 : Int) * 5865240200174030376829881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP0 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 0 q11EdgeS005G033082F00LogP0 q11EdgeS005G033082F00LogP1 q11EdgeS005G033082F00LogP0_exact hBridge19
theorem q11EdgeS005G033082F00LogP2_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F00LogP2 := by
  have hBridge1 : q11EdgeS005G033082F00LogP2 = N3.frac (2464226231990850471760520110818344884584504241) (34401042605737499924437819776891950381619214474161) := by simp only [q11EdgeS005G033082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP1 = N3.frac (49640973318326973268921) (5865240200174030376829881) := by simp only [q11EdgeS005G033082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34401042605737499924437819776891950381619214474161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49640973318326973268921 : Int) * (49640973318326973268921 : Int) * (34401042605737499924437819776891950381619214474161 : Int) = (2464226231990850471760520110818344884584504241 : Int) * 5865240200174030376829881 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP1 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (2464226231990850471760520110818344884584504241) (34401042605737499924437819776891950381619214474161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34401042605737499924437819776891950381619214474161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34401042605737499924437819776891950381619214474161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2464226231990850471760520110818344884584504241 : Int) * 34401042605737499924437819776891950381619214474161 = (2464226231990850471760520110818344884584504241 : Int) * 34401042605737499924437819776891950381619214474161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP1 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 1 q11EdgeS005G033082F00LogP1 q11EdgeS005G033082F00LogP2 q11EdgeS005G033082F00LogP1_exact hBridge19
theorem q11EdgeS005G033082F00LogP3_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F00LogP3 := by
  have hBridge1 : q11EdgeS005G033082F00LogP3 = N3.frac (122326588632579222395226618191450313819086599947066215450541957993961) (201770378019071161612326951463623625973863482376824362530611416441567204841) := by simp only [q11EdgeS005G033082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP2 = N3.frac (2464226231990850471760520110818344884584504241) (34401042605737499924437819776891950381619214474161) := by simp only [q11EdgeS005G033082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (34401042605737499924437819776891950381619214474161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (201770378019071161612326951463623625973863482376824362530611416441567204841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2464226231990850471760520110818344884584504241 : Int) * (49640973318326973268921 : Int) * (201770378019071161612326951463623625973863482376824362530611416441567204841 : Int) = (122326588632579222395226618191450313819086599947066215450541957993961 : Int) * 34401042605737499924437819776891950381619214474161 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP2 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (122326588632579222395226618191450313819086599947066215450541957993961) (201770378019071161612326951463623625973863482376824362530611416441567204841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (201770378019071161612326951463623625973863482376824362530611416441567204841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (201770378019071161612326951463623625973863482376824362530611416441567204841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122326588632579222395226618191450313819086599947066215450541957993961 : Int) * 201770378019071161612326951463623625973863482376824362530611416441567204841 = (122326588632579222395226618191450313819086599947066215450541957993961 : Int) * 201770378019071161612326951463623625973863482376824362530611416441567204841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP2 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 2 q11EdgeS005G033082F00LogP2 q11EdgeS005G033082F00LogP3 q11EdgeS005G033082F00LogP2_exact hBridge19
theorem q11EdgeS005G033082F00LogP4_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F00LogP4 := by
  have hBridge1 : q11EdgeS005G033082F00LogP4 = N3.frac (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081) (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921) := by simp only [q11EdgeS005G033082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP3 = N3.frac (122326588632579222395226618191450313819086599947066215450541957993961) (201770378019071161612326951463623625973863482376824362530611416441567204841) := by simp only [q11EdgeS005G033082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (201770378019071161612326951463623625973863482376824362530611416441567204841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122326588632579222395226618191450313819086599947066215450541957993961 : Int) * (49640973318326973268921 : Int) * (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 : Int) = (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081 : Int) * 201770378019071161612326951463623625973863482376824362530611416441567204841 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP3 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081) (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081 : Int) * 1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 = (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081 : Int) * 1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP3 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 3 q11EdgeS005G033082F00LogP3 q11EdgeS005G033082F00LogP4 q11EdgeS005G033082F00LogP3_exact hBridge19
theorem q11EdgeS005G033082F00LogP5_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F00LogP5 := by
  have hBridge1 : q11EdgeS005G033082F00LogP5 = N3.frac (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601) (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401) := by simp only [q11EdgeS005G033082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP4 = N3.frac (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081) (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921) := by simp only [q11EdgeS005G033082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6072410922431824809003781471951229942792655061227032258946672311447198586938951295746986081 : Int) * (49640973318326973268921 : Int) * (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 : Int) = (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601 : Int) * 1183431732361766718669083343774888948999815918906840065811439728407544915949552663775692483736653921 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP4 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601) (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601 : Int) * 6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 = (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601 : Int) * 6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP4 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 4 q11EdgeS005G033082F00LogP4 q11EdgeS005G033082F00LogP5 q11EdgeS005G033082F00LogP4_exact hBridge19
theorem q11EdgeS005G033082F00LogP6_exact : (q11EdgeS005G033082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F00LogP6 := by
  have hBridge1 : q11EdgeS005G033082F00LogP6 = N3.frac (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521) (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281) := by simp only [q11EdgeS005G033082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082F00LogP5 = N3.frac (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601) (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401) := by simp only [q11EdgeS005G033082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge10 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge9.trans hBridge8
  have hInt11 : (6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (301440388578355499067346280934796923888787083027430214955775205136479083413972674097336943846072387441438056888601 : Int) * (49640973318326973268921 : Int) * (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 : Int) = (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521 : Int) * 6941111370809828171695355264617280534357768857740269813150961035156371366024703791804446167951884847708723420949362388613401 * 5865240200174030376829881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082F00LogP5 * (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521) (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521 : Int) * 40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 = (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521 : Int) * 40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082F00LogP5 * (q11EdgeS005G033082F00LogY ^ 2)) = q11EdgeS005G033082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00LogY ^ 2) 5 q11EdgeS005G033082F00LogP5 q11EdgeS005G033082F00LogP6 q11EdgeS005G033082F00LogP5_exact hBridge19
def q11EdgeS005G033082F00LogPositive : QI := ⟨((-660683951047 : Rat) / 549755813888), ((-330341975523 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082F00LogPositive_exact : logPos q11EdgeS005G033082F00LogArgument q11EdgeS005G033082F00LogK = q11EdgeS005G033082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082F00LogArgument q11EdgeS005G033082F00LogK q11EdgeS005G033082F00LogDown q11EdgeS005G033082F00LogUp q11EdgeS005G033082F00LogY q11EdgeS005G033082F00LogH0 q11EdgeS005G033082F00LogP6 q11EdgeS005G033082F00LogPositive
    q11EdgeS005G033082F00LogDown_exact q11EdgeS005G033082F00LogUp_exact q11EdgeS005G033082F00LogY_exact q11EdgeS005G033082F00LogH0_exact q11EdgeS005G033082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00LogDown = N3.frac (1322314171115) (1099511627776) := by simp only [q11EdgeS005G033082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F00LogUp = N3.frac (330578542779) (274877906944) := by simp only [q11EdgeS005G033082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F00LogY = N3.frac (222802543339) (2421825798891) := by simp only [q11EdgeS005G033082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082F00LogH0 = N3.frac (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924) (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795) := by simp only [q11EdgeS005G033082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F00LogP6 = N3.frac (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521) (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281) := by simp only [q11EdgeS005G033082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1322314171115 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2421825798891 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2421825798891 ≤ (222802543339 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (222802543339 : Int) * (893301851991569075305828566487986082944023441127272664382556283647388193436447436906897110803091571921062796571608890606765924 : Int) * (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) = (199029924593160532363439023864243762267964631452791082820964498062953984962280995403644411637719695048128229220086430466371674788638380236 : Int) * 2421825798891 * 890775959253927948700903925625884335242580336743334626021039999511734325306503653281570591553825222122619505688501506538719795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0) = N3.frac (199029924593160532363439023864243762267964631452791082820964498062953984962280995403644411637719695048128229220086430466371674788638380236) (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (199029924593160532363439023864243762267964631452791082820964498062953984962280995403644411637719695048128229220086430466371674788638380236 : Int) * (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) = (398059849186321064726878047728487524535929262905582165641928996125907969924561990807288823275439390096256458440172860932743349577276760472 : Int) * 1 * 2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) = N3.frac (398059849186321064726878047728487524535929262905582165641928996125907969924561990807288823275439390096256458440172860932743349577276760472) (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (98595641399038893594346069177092931168983550701085027331384624058253528779037982113103441120119352526929992358178015511998857508011213657998726426221613946473371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (222802543339 : Int) * (14963794286484260230758991986427272776717678957808925910721880602680230250489227779095221442255117727547114972325330168262118231312469521 : Int) * (98595641399038893594346069177092931168983550701085027331384624058253528779037982113103441120119352526929992358178015511998857508011213657998726426221613946473371 : Int) = (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 2421825798891 * 40711285445958874975200306118049477651902305036573928486906494575387226968654152095225385654791647367078973759495252470792528718671726103093653835281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) = N3.frac (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619) (98595641399038893594346069177092931168983550701085027331384624058253528779037982113103441120119352526929992358178015511998857508011213657998726426221613946473371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2421825798891 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (222802543339 : Int) * (222802543339 : Int) * (5865240200174030376829881 : Int) = (49640973318326973268921 : Int) * 2421825798891 * 2421825798891 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) = N3.frac (49640973318326973268921) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082F00LogY ^ 2) = (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogY) := pow_two q11EdgeS005G033082F00LogY
  have hBridge38 : (q11EdgeS005G033082F00LogY ^ 2) = N3.frac (49640973318326973268921) (5865240200174030376829881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5865240200174030376829881 - (49640973318326973268921 : Int) * 1) * (5865240200174030376829881 : Int) = (5815599226855703403560960 : Int) * 1 * 5865240200174030376829881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2)) = N3.frac (5815599226855703403560960) (5865240200174030376829881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (98595641399038893594346069177092931168983550701085027331384624058253528779037982113103441120119352526929992358178015511998857508011213657998726426221613946473371 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5865240200174030376829881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (97761168566392107802792133772166278959198786070060439846202503861786744474721456087372211919104076913238791666301560954767457239680473265087644568524116312719360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5815599226855703403560960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 5865240200174030376829881 * (97761168566392107802792133772166278959198786070060439846202503861786744474721456087372211919104076913238791666301560954767457239680473265087644568524116312719360 : Int) = (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 98595641399038893594346069177092931168983550701085027331384624058253528779037982113103441120119352526929992358178015511998857508011213657998726426221613946473371 * (5815599226855703403560960 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))) = N3.frac (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619) (97761168566392107802792133772166278959198786070060439846202503861786744474721456087372211919104076913238791666301560954767457239680473265087644568524116312719360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (97761168566392107802792133772166278959198786070060439846202503861786744474721456087372211919104076913238791666301560954767457239680473265087644568524116312719360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * (48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 : Int) = (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 1 * 97761168566392107802792133772166278959198786070060439846202503861786744474721456087372211919104076913238791666301560954767457239680473265087644568524116312719360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2)))) = N3.frac (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619) (48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G033082F00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G033082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G033082F00LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G033082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((330578542779 : Int) * 1099511627776 - (1322314171115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1322314171115 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1322314171115 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1322314171115 : Int) = (1 : Int) * 1099511627776 * (1322314171115 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) / q11EdgeS005G033082F00LogDown) = N3.frac (1) (1322314171115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((398059849186321064726878047728487524535929262905582165641928996125907969924561990807288823275439390096256458440172860932743349577276760472 : Int) * 48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 - (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345) * (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) = (99212423621546184096445748734727140963228978136145639402782299708707152324602863934044054743286757271882600926757268003789263645089008182636872653148607280382039 : Int) * 2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 * 48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) = N3.frac (99212423621546184096445748734727140963228978136145639402782299708707152324602863934044054743286757271882600926757268003789263645089008182636872653148607280382039) (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((99212423621546184096445748734727140963228978136145639402782299708707152324602863934044054743286757271882600926757268003789263645089008182636872653148607280382039 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) * (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Int) = (-61624454339875837019027688836503510805927827090653776158599031975886227344387834960602525164601790757897711042614732837366290396553735944666155641184638706991871471879968273753 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogK : Rat) * L2.hi)) = N3.frac (-61624454339875837019027688836503510805927827090653776158599031975886227344387834960602525164601790757897711042614732837366290396553735944666155641184638706991871471879968273753) (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((398059849186321064726878047728487524535929262905582165641928996125907969924561990807288823275439390096256458440172860932743349577276760472 : Int) * 48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 + (3333971425030289972005034452919916142606215536164711567704651847754245439943124998204505793595847953386363277785930160421704759543938517303719070619 : Int) * 2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345) * (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) = (99212423621619531467796415114111251721193216291282976144577923363196654665253457333722803493247256399341709581731767995900554108618285687346839300529289099935657 : Int) * 2157304199153040918692319515292745377387224590313674181882747913392172232314370088546649771657054225594098511125674680065792127750270747345 * 48880584283196053901396066886083139479599393035030219923101251930893372237360728043686105959552038456619395833150780477383728619840236632543822284262058156359680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) = N3.frac (99212423621619531467796415114111251721193216291282976144577923363196654665253457333722803493247256399341709581731767995900554108618285687346839300529289099935657) (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1322314171115 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((99212423621619531467796415114111251721193216291282976144577923363196654665253457333722803493247256399341709581731767995900554108618285687346839300529289099935657 : Int) * 1322314171115 + (1 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) * (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) = (99212423622026156790931059702862976297576407913292392155634383241280061278960719292752835610472515624121028393231665088693769299518634336688133025712949153693609 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 * 1322314171115 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) / q11EdgeS005G033082F00LogDown)) = N3.frac (99212423622026156790931059702862976297576407913292392155634383241280061278960719292752835610472515624121028393231665088693769299518634336688133025712949153693609) (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((99212423622026156790931059702862976297576407913292392155634383241280061278960719292752835610472515624121028393231665088693769299518634336688133025712949153693609 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480) * (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Int) = (-61624454339830063255794438807667627806490672010941806609286128554546851486780367032556447907788007649262807917082149416522199709492526902636421754256001480960803233597405514407 : Int) * 537686427115156592915356735746914534275593323385332419154113771239827094610968008480547165555072423022813354164658585251221014818242602957982045126882639719956480 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) / q11EdgeS005G033082F00LogDown)) + ((q11EdgeS005G033082F00LogK : Rat) * L2.lo)) = N3.frac (-61624454339830063255794438807667627806490672010941806609286128554546851486780367032556447907788007649262807917082149416522199709492526902636421754256001480960803233597405514407) (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1321367902094 : Int) * 51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 ≤ (-61624454339875837019027688836503510805927827090653776158599031975886227344387834960602525164601790757897711042614732837366290396553735944666155641184638706991871471879968273753 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-61624454339875837019027688836503510805927827090653776158599031975886227344387834960602525164601790757897711042614732837366290396553735944666155641184638706991871471879968273753 : Int) * 1099511627776 < ((-1321367902094 : Int)+1) * 51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogK : Rat) * L2.hi))) = N3.frac (-1321367902094) 1099511627776 := root129_rdn_cert (-1321367902094 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1321367902092 : Int)-1) * 51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 < (-61624454339830063255794438807667627806490672010941806609286128554546851486780367032556447907788007649262807917082149416522199709492526902636421754256001480960803233597405514407 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-61624454339830063255794438807667627806490672010941806609286128554546851486780367032556447907788007649262807917082149416522199709492526902636421754256001480960803233597405514407 : Int) * 1099511627776 ≤ (-1321367902092 : Int) * 51277773581996592799697564673129514148291904772313348689471604465468129597756195877127377086169473936349234978166445279237843972992191596792416107834114048000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) / q11EdgeS005G033082F00LogDown)) + ((q11EdgeS005G033082F00LogK : Rat) * L2.lo))) = N3.frac (-1321367902092) 1099511627776 := root129_rup_cert (-1321367902092 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082F00LogPositive.lo = N3.frac (-660683951047) (549755813888) := by simp only [q11EdgeS005G033082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082F00LogPositive.hi = N3.frac (-330341975523) (274877906944) := by simp only [q11EdgeS005G033082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1321367902094 : Int) * 549755813888 = (-660683951047 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogK : Rat) * L2.hi))) = q11EdgeS005G033082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1321367902092 : Int) * 274877906944 = (-330341975523 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082F00LogY * q11EdgeS005G033082F00LogP6) / ((1 : Rat) - (q11EdgeS005G033082F00LogY ^ 2))))) + ((q11EdgeS005G033082F00LogUp - q11EdgeS005G033082F00LogDown) / q11EdgeS005G033082F00LogDown)) + ((q11EdgeS005G033082F00LogK : Rat) * L2.lo))) = q11EdgeS005G033082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082F00LogValue : QI := ⟨((-660683951047 : Rat) / 549755813888), ((-330341975523 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082F00LogValue_exact : logI q11EdgeS005G033082F00LogArgument = q11EdgeS005G033082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082F00LogArgument q11EdgeS005G033082F00LogK q11EdgeS005G033082F00LogPositive q11EdgeS005G033082F00LogValue q11EdgeS005G033082F00LogK_exact q11EdgeS005G033082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00LogArgument = N3.frac (11802578929165481035863137173022160767406909481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (11802578929165481035863137173022160767406909481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F00LogPositive.lo = N3.frac (-660683951047) (549755813888) := by simp only [q11EdgeS005G033082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082F00LogPositive.hi = N3.frac (-330341975523) (274877906944) := by simp only [q11EdgeS005G033082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082F00LogValue.lo = N3.frac (-660683951047) (549755813888) := by simp only [q11EdgeS005G033082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082F00LogValue.hi = N3.frac (-330341975523) (274877906944) := by simp only [q11EdgeS005G033082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-660683951047 : Int) * 549755813888 = (-660683951047 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082F00LogPositive.lo = q11EdgeS005G033082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-330341975523 : Int) * 274877906944 = (-330341975523 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082F00LogPositive.hi = q11EdgeS005G033082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082F00AtanMagnitude : Rat := ((82089001665945530223309 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082F00AtanReduced : Rat := ((71161609977950000000000 : Rat) / 82089001665945530223309)
def q11EdgeS005G033082F00AtanRatio : Rat := ((38379434913963409330073 : Rat) / 541840836597632120893236)
def q11EdgeS005G033082F00AtanDown : Rat := ((38940065149 : Rat) / 549755813888)
def q11EdgeS005G033082F00AtanUp : Rat := ((77880130299 : Rat) / 1099511627776)
def q11EdgeS005G033082F00AtanIndex : Nat := 3
theorem q11EdgeS005G033082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082F00AtanArgument = q11EdgeS005G033082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082F00AtanArgument = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 71161609977950000000000 ≤ (82089001665945530223309 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G033082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082F00AtanMagnitude = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (82089001665945530223309 : Int) * 71161609977950000000000 = (82089001665945530223309 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G033082F00AtanArgument = q11EdgeS005G033082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G033082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082F00AtanMagnitude = q11EdgeS005G033082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G033082F00AtanMagnitude = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (82089001665945530223309 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (82089001665945530223309 : Int) = (71161609977950000000000 : Int) * 1 * (82089001665945530223309 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082F00AtanMagnitude) = N3.frac (71161609977950000000000) (82089001665945530223309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082F00AtanReduced = N3.frac (71161609977950000000000) (82089001665945530223309) := by simp only [q11EdgeS005G033082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 82089001665945530223309 = (71161609977950000000000 : Int) * 82089001665945530223309 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082F00AtanMagnitude) = q11EdgeS005G033082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082F00AtanIndex_exact : atIdx q11EdgeS005G033082F00AtanReduced = q11EdgeS005G033082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G033082F00AtanReduced = N3.frac (71161609977950000000000) (82089001665945530223309) := by simp only [q11EdgeS005G033082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (82089001665945530223309 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 82089001665945530223309 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (82089001665945530223309 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 82089001665945530223309 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (82089001665945530223309 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 82089001665945530223309 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G033082F00AtanIndex]
theorem q11EdgeS005G033082F00AtanRatio_exact : (q11EdgeS005G033082F00AtanReduced - (q11EdgeS005G033082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082F00AtanReduced * ((q11EdgeS005G033082F00AtanIndex : Rat) / 4)) = q11EdgeS005G033082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G033082F00AtanReduced = N3.frac (71161609977950000000000) (82089001665945530223309) := by simp only [q11EdgeS005G033082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G033082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G033082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (328356006663782120893236 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (3 : Int) * 82089001665945530223309) * (328356006663782120893236 : Int) = (38379434913963409330073 : Int) * 82089001665945530223309 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082F00AtanReduced - ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (38379434913963409330073) (328356006663782120893236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (82089001665945530223309 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27363000555315176741103 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (3 : Int) * (27363000555315176741103 : Int) = (17790402494487500000000 : Int) * 82089001665945530223309 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082F00AtanReduced * ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (27363000555315176741103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27363000555315176741103 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27363000555315176741103 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 27363000555315176741103 + (17790402494487500000000 : Int) * 1) * (27363000555315176741103 : Int) = (45153403049802676741103 : Int) * 1 * 27363000555315176741103 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082F00AtanReduced * ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45153403049802676741103) (27363000555315176741103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (328356006663782120893236 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (27363000555315176741103 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (541840836597632120893236 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45153403049802676741103 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (38379434913963409330073 : Int) * 27363000555315176741103 * (541840836597632120893236 : Int) = (38379434913963409330073 : Int) * 328356006663782120893236 * (45153403049802676741103 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082F00AtanReduced - ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F00AtanReduced * ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38379434913963409330073) (541840836597632120893236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082F00AtanRatio = N3.frac (38379434913963409330073) (541840836597632120893236) := by simp only [q11EdgeS005G033082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (541840836597632120893236 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (541840836597632120893236 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (38379434913963409330073 : Int) * 541840836597632120893236 = (38379434913963409330073 : Int) * 541840836597632120893236 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082F00AtanReduced - ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082F00AtanReduced * ((q11EdgeS005G033082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082F00AtanDown_exact : rdn q11EdgeS005G033082F00AtanRatio = q11EdgeS005G033082F00AtanDown := by
  have hBridge1 : q11EdgeS005G033082F00AtanRatio = N3.frac (38379434913963409330073) (541840836597632120893236) := by simp only [q11EdgeS005G033082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (541840836597632120893236 : Nat) := by decide +kernel
  have hInt3 : (77880130298 : Int) * 541840836597632120893236 ≤ (38379434913963409330073 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38379434913963409330073 : Int) * 1099511627776 < ((77880130298 : Int)+1) * 541840836597632120893236 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082F00AtanRatio) = N3.frac (77880130298) 1099511627776 := root129_rdn_cert (77880130298 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77880130298 : Int) * 549755813888 = (38940065149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082F00AtanRatio) = q11EdgeS005G033082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082F00AtanUp_exact : rup q11EdgeS005G033082F00AtanRatio = q11EdgeS005G033082F00AtanUp := by
  have hBridge1 : q11EdgeS005G033082F00AtanRatio = N3.frac (38379434913963409330073) (541840836597632120893236) := by simp only [q11EdgeS005G033082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (541840836597632120893236 : Nat) := by decide +kernel
  have hInt3 : ((77880130299 : Int)-1) * 541840836597632120893236 < (38379434913963409330073 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38379434913963409330073 : Int) * 1099511627776 ≤ (77880130299 : Int) * 541840836597632120893236 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082F00AtanRatio) = N3.frac (77880130299) 1099511627776 := root129_rup_cert (77880130299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082F00AtanUp = N3.frac (77880130299) (1099511627776) := by simp only [q11EdgeS005G033082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77880130299 : Int) * 1099511627776 = (77880130299 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082F00AtanRatio) = q11EdgeS005G033082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082F00AtanH0 : Rat := ((8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G033082F00AtanH1 : Rat := ((9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G033082F00AtanH2 : Rat := ((19063346199350160241564135803477262050715748135158901850216717547506872317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G033082F00AtanH3 : Rat := ((9007898502869536545868020123254202719180240979439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G033082F00AtanH4 : Rat := ((3310899045875954950912175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G033082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082F00AtanP1 : Rat := ((1516328673808364392201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G033082F00AtanP2 : Rat := ((2299252647013433141906640749124492149624401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G033082F00AtanP3 : Rat := ((3486422716996250457761071536647378524490564836163797864803696601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G033082F00AtanP4 : Rat := ((5286562734798278983172921187906586962969915417250509663922754277950802246045374608801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G033082F00AtanP5 : Rat := ((8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G033082F00AtanP6 : Rat := ((12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G033082F00AtanH6_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 6 0 = q11EdgeS005G033082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082F00AtanH5_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 5 1 = q11EdgeS005G033082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1516328673808364392201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH6)) = q11EdgeS005G033082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 5 0 q11EdgeS005G033082F00AtanH6 q11EdgeS005G033082F00AtanH5 q11EdgeS005G033082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc93190643433803 : q11EdgeS005G033082F00AtanH4 = N3.frac (3310899045875954950912175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanH4_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 4 2 = q11EdgeS005G033082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH4 = N3.frac (3310899045875954950912175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc93190643433803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1516328673808364392201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1516328673808364392201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH5) = N3.frac (-1516328673808364392201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1516328673808364392201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310899045875954950912175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH5)) = N3.frac (3310899045875954950912175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310899045875954950912175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310899045875954950912175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH5)) = q11EdgeS005G033082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 4 1 q11EdgeS005G033082F00AtanH5 q11EdgeS005G033082F00AtanH4 q11EdgeS005G033082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a440da86a33c25a1 : q11EdgeS005G033082F00AtanH3 = N3.frac (9007898502869536545868020123254202719180240979439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanH3_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 3 3 = q11EdgeS005G033082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH3 = N3.frac (9007898502869536545868020123254202719180240979439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a440da86a33c25a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH4 = N3.frac (3310899045875954950912175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc93190643433803
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1516328673808364392201 : Int) * (3310899045875954950912175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5020411159346465788182825596828352134405947175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH4) = N3.frac (-5020411159346465788182825596828352134405947175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5020411159346465788182825596828352134405947175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9007898502869536545868020123254202719180240979439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH4)) = N3.frac (9007898502869536545868020123254202719180240979439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9007898502869536545868020123254202719180240979439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9007898502869536545868020123254202719180240979439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH4)) = q11EdgeS005G033082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 3 2 q11EdgeS005G033082F00AtanH4 q11EdgeS005G033082F00AtanH3 q11EdgeS005G033082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_837e56784b9baa90 : q11EdgeS005G033082F00AtanH2 = N3.frac (19063346199350160241564135803477262050715748135158901850216717547506872317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanH2_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 2 4 = q11EdgeS005G033082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH2 = N3.frac (19063346199350160241564135803477262050715748135158901850216717547506872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_837e56784b9baa90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH3 = N3.frac (9007898502869536545868020123254202719180240979439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a440da86a33c25a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1516328673808364392201 : Int) * (9007898502869536545868020123254202719180240979439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13658934790656515441001489350930500695745187139481936138759920172955239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH3) = N3.frac (-13658934790656515441001489350930500695745187139481936138759920172955239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13658934790656515441001489350930500695745187139481936138759920172955239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19063346199350160241564135803477262050715748135158901850216717547506872317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH3)) = N3.frac (19063346199350160241564135803477262050715748135158901850216717547506872317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19063346199350160241564135803477262050715748135158901850216717547506872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19063346199350160241564135803477262050715748135158901850216717547506872317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH3)) = q11EdgeS005G033082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 2 3 q11EdgeS005G033082F00AtanH3 q11EdgeS005G033082F00AtanH2 q11EdgeS005G033082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_17308a715cf708f6 : q11EdgeS005G033082F00AtanH1 = N3.frac (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanH1_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 1 5 = q11EdgeS005G033082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH1 = N3.frac (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17308a715cf708f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH2 = N3.frac (19063346199350160241564135803477262050715748135158901850216717547506872317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_837e56784b9baa90
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516328673808364392201 : Int) * (19063346199350160241564135803477262050715748135158901850216717547506872317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28906298460810352205183241152122413527372788789938160864973084973931961379236729524402217599717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH2) = N3.frac (-28906298460810352205183241152122413527372788789938160864973084973931961379236729524402217599717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28906298460810352205183241152122413527372788789938160864973084973931961379236729524402217599717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH2)) = N3.frac (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH2)) = q11EdgeS005G033082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 1 4 q11EdgeS005G033082F00AtanH2 q11EdgeS005G033082F00AtanH1 q11EdgeS005G033082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0561b578469e858 : q11EdgeS005G033082F00AtanH0 = N3.frac (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanH0_exact : hsum (-q11EdgeS005G033082F00AtanDown ^ 2) 0 6 = q11EdgeS005G033082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge8 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (-1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082F00AtanH0 = N3.frac (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0561b578469e858
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082F00AtanH1 = N3.frac (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17308a715cf708f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1516328673808364392201 : Int) * (9608066461260483183600481097230036541027798005436366328544531044067723442045137627024508760571163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14568986675065733178311376265375189676971739078864328475413779140414397323407677150999019633670808770226407012102699763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH1) = N3.frac (-14568986675065733178311376265375189676971739078864328475413779140414397323407677150999019633670808770226407012102699763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14568986675065733178311376265375189676971739078864328475413779140414397323407677150999019633670808770226407012102699763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH1)) = N3.frac (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082F00AtanDown ^ 2)) * q11EdgeS005G033082F00AtanH1)) = q11EdgeS005G033082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082F00AtanDown ^ 2) 0 5 q11EdgeS005G033082F00AtanH1 q11EdgeS005G033082F00AtanH0 q11EdgeS005G033082F00AtanH1_exact hBridge33
theorem q11EdgeS005G033082F00AtanP0_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47b5ec2857ebbb51 : q11EdgeS005G033082F00AtanP1 = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP1_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP1 = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47b5ec2857ebbb51
  have hBridge2 : q11EdgeS005G033082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP0 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1516328673808364392201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1516328673808364392201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP0 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 0 q11EdgeS005G033082F00AtanP0 q11EdgeS005G033082F00AtanP1 q11EdgeS005G033082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5311a8cc17830f1b : q11EdgeS005G033082F00AtanP2 = N3.frac (2299252647013433141906640749124492149624401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP2_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP2 = N3.frac (2299252647013433141906640749124492149624401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5311a8cc17830f1b
  have hBridge2 : q11EdgeS005G033082F00AtanP1 = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47b5ec2857ebbb51
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1516328673808364392201 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2299252647013433141906640749124492149624401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP1 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (2299252647013433141906640749124492149624401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2299252647013433141906640749124492149624401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2299252647013433141906640749124492149624401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP1 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 1 q11EdgeS005G033082F00AtanP1 q11EdgeS005G033082F00AtanP2 q11EdgeS005G033082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd0e72b224cde446 : q11EdgeS005G033082F00AtanP3 = N3.frac (3486422716996250457761071536647378524490564836163797864803696601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP3_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP3 = N3.frac (3486422716996250457761071536647378524490564836163797864803696601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd0e72b224cde446
  have hBridge2 : q11EdgeS005G033082F00AtanP2 = N3.frac (2299252647013433141906640749124492149624401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5311a8cc17830f1b
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2299252647013433141906640749124492149624401 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3486422716996250457761071536647378524490564836163797864803696601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP2 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (3486422716996250457761071536647378524490564836163797864803696601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3486422716996250457761071536647378524490564836163797864803696601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3486422716996250457761071536647378524490564836163797864803696601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP2 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 2 q11EdgeS005G033082F00AtanP2 q11EdgeS005G033082F00AtanP3 q11EdgeS005G033082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_841b9daff61e2e64 : q11EdgeS005G033082F00AtanP4 = N3.frac (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP4_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP4 = N3.frac (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_841b9daff61e2e64
  have hBridge2 : q11EdgeS005G033082F00AtanP3 = N3.frac (3486422716996250457761071536647378524490564836163797864803696601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd0e72b224cde446
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3486422716996250457761071536647378524490564836163797864803696601 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP3 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP3 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 3 q11EdgeS005G033082F00AtanP3 q11EdgeS005G033082F00AtanP4 q11EdgeS005G033082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d183f06d6282b7f : q11EdgeS005G033082F00AtanP5 = N3.frac (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP5_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP5 = N3.frac (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d183f06d6282b7f
  have hBridge2 : q11EdgeS005G033082F00AtanP4 = N3.frac (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_841b9daff61e2e64
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5286562734798278983172921187906586962969915417250509663922754277950802246045374608801 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP4 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP4 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 4 q11EdgeS005G033082F00AtanP4 q11EdgeS005G033082F00AtanP5 q11EdgeS005G033082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71ac393dd860d3f8 : q11EdgeS005G033082F00AtanP6 = N3.frac (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanP6_exact : (q11EdgeS005G033082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G033082F00AtanP6 = N3.frac (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71ac393dd860d3f8
  have hBridge2 : q11EdgeS005G033082F00AtanP5 = N3.frac (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d183f06d6282b7f
  have hBridge3 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38940065149 : Int) * (38940065149 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1516328673808364392201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082F00AtanDown ^ 2) = (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanDown) := pow_two q11EdgeS005G033082F00AtanDown
  have hBridge10 : (q11EdgeS005G033082F00AtanDown ^ 2) = N3.frac (1516328673808364392201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8016166660661394365186052056965389400063055065447232797383753523824607168340975251755929352583778510361001 : Int) * (1516328673808364392201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082F00AtanP5 * (q11EdgeS005G033082F00AtanDown ^ 2)) = N3.frac (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082F00AtanP5 * (q11EdgeS005G033082F00AtanDown ^ 2)) = q11EdgeS005G033082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082F00AtanDown ^ 2) 5 q11EdgeS005G033082F00AtanP5 q11EdgeS005G033082F00AtanP6 q11EdgeS005G033082F00AtanP5_exact hBridge19
def q11EdgeS005G033082F00AtanSeries : QI := ⟨((1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731 : Rat) / (45045 * 2 ^ 507)), ((1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G033082F00AtanShifted : QI := ⟨((1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G033082F00AtanPositive : QI := ⟨((1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G033082F00AtanValue : QI := ⟨((14715962469 : Rat) / 17179869184), ((470910799009 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ac370772a227a831 : q11EdgeS005G033082F00AtanSeries.lo = N3.frac (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc717ec29743b36f : q11EdgeS005G033082F00AtanSeries.hi = N3.frac (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanSeries_exact : atser q11EdgeS005G033082F00AtanRatio = q11EdgeS005G033082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082F00AtanRatio q11EdgeS005G033082F00AtanDown q11EdgeS005G033082F00AtanUp q11EdgeS005G033082F00AtanH0 q11EdgeS005G033082F00AtanP6 q11EdgeS005G033082F00AtanSeries
    q11EdgeS005G033082F00AtanDown_exact q11EdgeS005G033082F00AtanUp_exact q11EdgeS005G033082F00AtanH0_exact q11EdgeS005G033082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00AtanDown = N3.frac (38940065149) (549755813888) := by simp only [q11EdgeS005G033082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082F00AtanUp = N3.frac (77880130299) (1099511627776) := by simp only [q11EdgeS005G033082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082F00AtanH0 = N3.frac (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0561b578469e858
  have hBridge7 : q11EdgeS005G033082F00AtanP6 = N3.frac (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71ac393dd860d3f8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (38940065149 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38940065149 : Int) * (8723219907437373976936688556342472607737511241539553124608799766185116862723813748036228665049608083735051416118336816397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (339682751504665092299391875832298640501046609236670073732613178033944417828643796942272615029293038097559949398512744324024431448153 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) = N3.frac (339682751504665092299391875832298640501046609236670073732613178033944417828643796942272615029293038097559949398512744324024431448153) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38940065149 : Int) * (12155143361587517110519711586326038521237451234590790198234431469034511372555229161584449423994374779040894941741648754458953201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) = N3.frac (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat)) = N3.frac (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((339682751504665092299391875832298640501046609236670073732613178033944417828643796942272615029293038097559949398512744324024431448153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) - ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat))) = N3.frac (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((339682751504665092299391875832298640501046609236670073732613178033944417828643796942272615029293038097559949398512744324024431448153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (473322074395652780348789802420226077572069971173675852674639386179179648976682034152723108635636477705374928766684362025306341893282091949 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1334616558508123029366949711235328653658064807007104653868999641720293525788720320045524275844410264448403913599565365423253981366910009039792992355795505301 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) + ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat))) = N3.frac (1334616558508123029366949711235328653658064807007104653868999641720293525788720320045524275844410264448403913599565365423253981366910009039792992355795505301) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((77880130299 : Int) * 549755813888 - (38940065149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082F00AtanUp - q11EdgeS005G033082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1334616558508123029366949711235328653658064807007104653868999641720293525788720320045524275844410264448403913599565365423253981366910009039792992355795505301 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) + ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F00AtanUp - q11EdgeS005G033082F00AtanDown)) = N3.frac (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082F00AtanSeries.lo = N3.frac (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac370772a227a831
  have hBridge52 : q11EdgeS005G033082F00AtanSeries.hi = N3.frac (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc717ec29743b36f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) - ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat))) = q11EdgeS005G033082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanH0) + ((q11EdgeS005G033082F00AtanDown * q11EdgeS005G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G033082F00AtanUp - q11EdgeS005G033082F00AtanDown)) = q11EdgeS005G033082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ee2a28a54a00810b : q11EdgeS005G033082F00AtanShifted.lo = N3.frac (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ff04ddff8ff46e9 : q11EdgeS005G033082F00AtanShifted.hi = N3.frac (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanShifted_exact : atanS q11EdgeS005G033082F00AtanReduced = q11EdgeS005G033082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082F00AtanReduced q11EdgeS005G033082F00AtanRatio q11EdgeS005G033082F00AtanIndex q11EdgeS005G033082F00AtanSeries q11EdgeS005G033082F00AtanShifted
    q11EdgeS005G033082F00AtanIndex_exact q11EdgeS005G033082F00AtanRatio_exact q11EdgeS005G033082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082F00AtanSeries.lo = N3.frac (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac370772a227a831
  have hBridge9 : q11EdgeS005G033082F00AtanSeries.hi = N3.frac (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc717ec29743b36f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1334616558508119749244974149361560836544734034840387079424099408146634490537774098330556867437913586077261068638774867174997628244281173666843671910898298731 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G033082F00AtanSeries.lo) = N3.frac (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1334616558525288454592655750061327682859240731841387564432518150691295811585390836399911036386197274752663556646549545612751510825934112319147672630651687061 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G033082F00AtanSeries.hi) = N3.frac (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082F00AtanShifted.lo = N3.frac (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee2a28a54a00810b
  have hBridge21 : q11EdgeS005G033082F00AtanShifted.hi = N3.frac (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ff04ddff8ff46e9
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G033082F00AtanSeries.lo) = q11EdgeS005G033082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G033082F00AtanSeries.hi) = q11EdgeS005G033082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9368074017d9dbcd : q11EdgeS005G033082F00AtanPositive.lo = N3.frac (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbbbbb2e8a481444 : q11EdgeS005G033082F00AtanPositive.hi = N3.frac (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082F00AtanPositive_exact : atanP q11EdgeS005G033082F00AtanMagnitude = q11EdgeS005G033082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082F00AtanMagnitude q11EdgeS005G033082F00AtanReduced q11EdgeS005G033082F00AtanShifted q11EdgeS005G033082F00AtanPositive
    q11EdgeS005G033082F00AtanReduced_exact q11EdgeS005G033082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00AtanMagnitude = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (82089001665945530223309 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082F00AtanShifted.lo = N3.frac (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee2a28a54a00810b
  have hBridge24 : q11EdgeS005G033082F00AtanShifted.hi = N3.frac (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ff04ddff8ff46e9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1285532874653273312726094101456405939845788488274883024858804292898689189864312532382657824291194446003678716863203603435048267295789419090829784542397208600410684113042053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F00AtanShifted.hi) = N3.frac (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1285532874651635977390691118236195854428712954825006126751628144618730981561983667321101186208094899090821065021534169498844484356877193424084970126574665218352429919618427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F00AtanShifted.lo) = N3.frac (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082F00AtanPositive.lo = N3.frac (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9368074017d9dbcd
  have hBridge46 : q11EdgeS005G033082F00AtanPositive.hi = N3.frac (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbbbbb2e8a481444
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082F00AtanShifted.hi) = q11EdgeS005G033082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082F00AtanShifted.lo) = q11EdgeS005G033082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082F00AtanValue_exact : atanI q11EdgeS005G033082F00AtanArgument = q11EdgeS005G033082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082F00AtanArgument q11EdgeS005G033082F00AtanMagnitude q11EdgeS005G033082F00AtanPositive q11EdgeS005G033082F00AtanValue
    q11EdgeS005G033082F00AtanMagnitude_exact q11EdgeS005G033082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00AtanArgument = N3.frac (82089001665945530223309) (71161609977950000000000) := by simp only [q11EdgeS005G033082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71161609977950000000000 ≤ (82089001665945530223309 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G033082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082F00AtanPositive.lo = N3.frac (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9368074017d9dbcd
  have hBridge10 : q11EdgeS005G033082F00AtanPositive.hi = N3.frac (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbbbbb2e8a481444
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (941821598016 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 682615609846410349277809559603049361259298993198969559620038974442354833134611736543399718371012336418108096683414292865659466566105488685928157263257897478395831204708352 rfl
  have hInt13 : (1541783162756455316420996795499819457728605165769541603789606635650214271339874681070541143933889459207097262872862448128700416232009908961795187622961060948354564877698427 : Int) * 1099511627776 < ((941821598016 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1117309682300583187523266244762175294644004729506228846657730308710603502547133445643085893308923610345340275954841852136906345459155833702831407254118102521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS005G033082F00AtanPositive.lo) = N3.frac (941821598016) 1099511627776 := root129_rdn_cert (941821598016 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((941821598018 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 682959567438707753075005100422055442201563854233566074439628008353039861564069499800526628066811158300750310271548460167588236179511094227555355766325946286329696782123007 rfl
  have hInt17 : (1541783162758092651765399405180764510829686078241244625176299302543698471673592392547862573695397732030887342772931561798721441034113415353552831098909910942356616893708933 : Int) * 1099511627776 ≤ (941821598018 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1116965724708285783726070703943169213701739868471632331838141274799918474117675682385958983613124788462698062366707684834977575845750228161204208751050053713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS005G033082F00AtanPositive.hi) = N3.frac (941821598018) 1099511627776 := root129_rup_cert (941821598018 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G033082F00AtanValue.lo = N3.frac (14715962469) (17179869184) := by simp only [q11EdgeS005G033082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G033082F00AtanValue.hi = N3.frac (470910799009) (549755813888) := by simp only [q11EdgeS005G033082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (941821598016 : Int) * 17179869184 = (14715962469 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G033082F00AtanPositive.lo) = q11EdgeS005G033082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (941821598018 : Int) * 549755813888 = (470910799009 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G033082F00AtanPositive.hi) = q11EdgeS005G033082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G033082F00 : EV := ⟨⟨((-97752755601 : Rat) / 274877906944), ((-195505511201 : Rat) / 549755813888)⟩, ⟨((-660683951047 : Rat) / 1099511627776), ((-330341975523 : Rat) / 549755813888)⟩, ⟨((14715962469 : Rat) / 17179869184), ((470910799009 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G033082F00AtU_exact : edge q11EdgeS005G033082F00U q11EdgeS005G033082Y = q11EdgeS005G033082F00 := by
  refine q11Edge082_exact q11EdgeS005G033082F00U q11EdgeS005G033082Y q11EdgeS005G033082F00LogArgument q11EdgeS005G033082F00AtanArgument q11EdgeS005G033082F00LogValue q11EdgeS005G033082F00AtanValue q11EdgeS005G033082F00
    q11EdgeS005G033082F00LogArgument_exact q11EdgeS005G033082F00AtanArgument_exact q11EdgeS005G033082F00LogValue_exact q11EdgeS005G033082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082F00U = N3.frac (82089001665945530223309) (198130364968397742205000) := by simp only [q11EdgeS005G033082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (198130364968397742205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 198130364968397742205000 ≤ (82089001665945530223309 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G033082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082F00LogValue.lo = N3.frac (-660683951047) (549755813888) := by simp only [q11EdgeS005G033082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082F00LogValue.hi = N3.frac (-330341975523) (274877906944) := by simp only [q11EdgeS005G033082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-660683951047 : Int) * (1099511627776 : Int) = (-660683951047 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) = N3.frac (-660683951047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-330341975523 : Int) * (549755813888 : Int) = (-330341975523 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) = N3.frac (-330341975523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082F00AtanValue.lo = N3.frac (14715962469) (17179869184) := by simp only [q11EdgeS005G033082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082F00AtanValue.hi = N3.frac (470910799009) (549755813888) := by simp only [q11EdgeS005G033082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-660683951047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1760195578823 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1760195578823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (82089001665945530223309 : Int) * (-1760195578823 : Int) * (217846640098255968330422765486080000 : Int) = (-144492697802391203859007025701385307 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) - (1 : Rat))) = N3.frac (-144492697802391203859007025701385307) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (31470541341856966578798592 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (14715962469 : Int) * (31470541341856966578798592 : Int) = (9682059741763388660859375 : Int) * 39626072993679548441 * 17179869184 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.lo) = N3.frac (9682059741763388660859375) (31470541341856966578798592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (31470541341856966578798592 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-144492697802391203859007025701385307 : Int) * 31470541341856966578798592 + (9682059741763388660859375 : Int) * 217846640098255968330422765486080000) * (217846640098255968330422765486080000 : Int) = (-77471156575567004335259825701385307 : Int) * 217846640098255968330422765486080000 * 31470541341856966578798592 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.lo)) = N3.frac (-77471156575567004335259825701385307) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-330341975523 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-880097789411 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) - (1 : Rat)) = N3.frac (-880097789411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (82089001665945530223309 : Int) * (-880097789411 : Int) * (108923320049127984165211382743040000 : Int) = (-72246348901154557428670540085580999 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) - (1 : Rat))) = N3.frac (-72246348901154557428670540085580999) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (470910799009 : Int) * (170192687576762475258142785536 : Int) = (52360579083567595893518046875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.hi) = N3.frac (52360579083567595893518046875) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-72246348901154557428670540085580999 : Int) * 170192687576762475258142785536 + (52360579083567595893518046875 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (-38735578287671296056818990085580999 : Int) * 108923320049127984165211382743040000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.hi)) = N3.frac (-38735578287671296056818990085580999) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt79 : (-391011022404 : Int) * 217846640098255968330422765486080000 ≤ (-77471156575567004335259825701385307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-77471156575567004335259825701385307 : Int) * 1099511627776 < ((-391011022404 : Int)+1) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.lo))) = N3.frac (-391011022404) 1099511627776 := root129_rdn_cert (-391011022404 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt83 : ((-391011022402 : Int)-1) * 108923320049127984165211382743040000 < (-38735578287671296056818990085580999 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-38735578287671296056818990085580999 : Int) * 1099511627776 ≤ (-391011022402 : Int) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.hi))) = N3.frac (-391011022402) 1099511627776 := root129_rup_cert (-391011022402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082F00.g.lo = N3.frac (-97752755601) (274877906944) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-391011022404 : Int) * 274877906944 = (-97752755601 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.lo))) = q11EdgeS005G033082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082F00.g.hi = N3.frac (-195505511201) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-391011022402 : Int) * 549755813888 = (-195505511201 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082F00AtanValue.hi))) = q11EdgeS005G033082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082F00.l.lo = N3.frac (-660683951047) (1099511627776) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-660683951047 : Int) * 1099511627776 = (-660683951047 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.lo) = q11EdgeS005G033082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082F00.l.hi = N3.frac (-330341975523) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-330341975523 : Int) * 549755813888 = (-330341975523 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082F00LogValue.hi) = q11EdgeS005G033082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082F00.a.lo = N3.frac (14715962469) (17179869184) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (14715962469 : Int) * 17179869184 = (14715962469 : Int) * 17179869184 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082F00AtanValue.lo = q11EdgeS005G033082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082F00.a.hi = N3.frac (470910799009) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (470910799009 : Int) * 549755813888 = (470910799009 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082F00AtanValue.hi = q11EdgeS005G033082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082F00_exact : edge (q11EdgeS005G033082X + frequencyEdge 0) q11EdgeS005G033082Y = q11EdgeS005G033082F00 := by
  rw [q11EdgeS005G033082F00U_exact]
  exact q11EdgeS005G033082F00AtU_exact

end Li2Lean.P0.Q11Data
end
