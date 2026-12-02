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

def q11EdgeS005G033082P07U : Rat := ((-29984105175962600107477 : Rat) / 24766295621049717775625)
def q11EdgeS005G033082P07LogArgument : Rat := ((978171168432153951971011856816364731951305529 : Rat) / 613369398789226425898497067933463097844140625)
def q11EdgeS005G033082P07AtanArgument : Rat := ((-29984105175962600107477 : Rat) / 8895201247243750000000)
theorem q11EdgeS005G033082P07U_exact : q11EdgeS005G033082X - pinnedEdge 7 = q11EdgeS005G033082P07U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (36 : Int) * 198130364968397742205000) * (24766295621049717775625 : Int) = (-29984105175962600107477 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 7) = N3.frac (-29984105175962600107477) (24766295621049717775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P07U = N3.frac (-29984105175962600107477) (24766295621049717775625) := by simp only [q11EdgeS005G033082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-29984105175962600107477 : Int) * 24766295621049717775625 = (-29984105175962600107477 : Int) * 24766295621049717775625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 7) = q11EdgeS005G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P07LogArgument_exact : q11EdgeS005G033082P07U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P07LogArgument := by
  have hBridge1 : q11EdgeS005G033082P07U = N3.frac (-29984105175962600107477) (24766295621049717775625) := by simp only [q11EdgeS005G033082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29984105175962600107477 : Int) * (-29984105175962600107477 : Int) * (613369398789226425898497067933463097844140625 : Int) = (899046563203187186354039942753864731951305529 : Int) * 24766295621049717775625 * 24766295621049717775625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07U * q11EdgeS005G033082P07U) = N3.frac (899046563203187186354039942753864731951305529) (613369398789226425898497067933463097844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07U ^ 2) = (q11EdgeS005G033082P07U * q11EdgeS005G033082P07U) := pow_two q11EdgeS005G033082P07U
  have hBridge8 : (q11EdgeS005G033082P07U ^ 2) = N3.frac (899046563203187186354039942753864731951305529) (613369398789226425898497067933463097844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((899046563203187186354039942753864731951305529 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 613369398789226425898497067933463097844140625) * (613369398789226425898497067933463097844140625 : Int) = (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P07U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P07LogArgument = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := by simp only [q11EdgeS005G033082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 = (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P07U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P07AtanArgument_exact : q11EdgeS005G033082P07U / q11EdgeS005G033082Y = q11EdgeS005G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P07U = N3.frac (-29984105175962600107477) (24766295621049717775625) := by simp only [q11EdgeS005G033082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29984105175962600107477 : Int) * 39626072993679548441 * (8895201247243750000000 : Int) = (-29984105175962600107477 : Int) * 24766295621049717775625 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07U / q11EdgeS005G033082Y) = N3.frac (-29984105175962600107477) (8895201247243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P07AtanArgument = N3.frac (-29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-29984105175962600107477 : Int) * 8895201247243750000000 = (-29984105175962600107477 : Int) * 8895201247243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P07U / q11EdgeS005G033082Y) = q11EdgeS005G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P07LogK : Int := 1
def q11EdgeS005G033082P07LogDown : Rat := ((3424700667 : Rat) / 4294967296)
def q11EdgeS005G033082P07LogUp : Rat := ((876723370753 : Rat) / 1099511627776)
def q11EdgeS005G033082P07LogY : Rat := ((-870266629 : Rat) / 7719667963)
theorem q11EdgeS005G033082P07LogK_exact : logRed q11EdgeS005G033082P07LogArgument = q11EdgeS005G033082P07LogK := by
  have hBridge1 : q11EdgeS005G033082P07LogArgument = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := by simp only [q11EdgeS005G033082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (613369398789226425898497067933463097844140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (164717680456020207302549891017948018082048444 : Int) * 978171168432153951971011856816364731951305529 + (-262683606764781263619888334045921730427256683 : Int) * 613369398789226425898497067933463097844140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P07LogArgument.num = (978171168432153951971011856816364731951305529 : Int) ∧ q11EdgeS005G033082P07LogArgument.den = (613369398789226425898497067933463097844140625 : Nat) := N3.canonical hInt2 (164717680456020207302549891017948018082048444) (-262683606764781263619888334045921730427256683) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 978171168432153951971011856816364731951305529 := by decide +kernel
  have hInt6 : (978171168432153951971011856816364731951305529 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 978171168432153951971011856816364731951305529 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 613369398789226425898497067933463097844140625 := by decide +kernel
  have hInt9 : (613369398789226425898497067933463097844140625 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 613369398789226425898497067933463097844140625 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1226738797578452851796994135866926195688281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (978171168432153951971011856816364731951305529 : Int) * 1 * (1226738797578452851796994135866926195688281250 : Int) = (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P07LogArgument / pow2z (1 : Int)) = N3.frac (978171168432153951971011856816364731951305529) (1226738797578452851796994135866926195688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1226738797578452851796994135866926195688281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (978171168432153951971011856816364731951305529 : Int) * 3 ≤ (4 : Int) * 1226738797578452851796994135866926195688281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1226738797578452851796994135866926195688281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1226738797578452851796994135866926195688281250 ≤ (978171168432153951971011856816364731951305529 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 978171168432153951971011856816364731951305529 : Int) - (Nat.log2 613369398789226425898497067933463097844140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G033082P07LogDown_exact : rdn (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK) = q11EdgeS005G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogArgument = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := by simp only [q11EdgeS005G033082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1226738797578452851796994135866926195688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (978171168432153951971011856816364731951305529 : Int) * 1 * (1226738797578452851796994135866926195688281250 : Int) = (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK) = N3.frac (978171168432153951971011856816364731951305529) (1226738797578452851796994135866926195688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1226738797578452851796994135866926195688281250 : Nat) := by decide +kernel
  have hInt17 : (876723370752 : Int) * 1226738797578452851796994135866926195688281250 ≤ (978171168432153951971011856816364731951305529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (978171168432153951971011856816364731951305529 : Int) * 1099511627776 < ((876723370752 : Int)+1) * 1226738797578452851796994135866926195688281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK)) = N3.frac (876723370752) 1099511627776 := root129_rdn_cert (876723370752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P07LogDown = N3.frac (3424700667) (4294967296) := by simp only [q11EdgeS005G033082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (876723370752 : Int) * 4294967296 = (3424700667 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK)) = q11EdgeS005G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P07LogUp_exact : rup (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK) = q11EdgeS005G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogArgument = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := by simp only [q11EdgeS005G033082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (613369398789226425898497067933463097844140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1226738797578452851796994135866926195688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (978171168432153951971011856816364731951305529 : Int) * 1 * (1226738797578452851796994135866926195688281250 : Int) = (978171168432153951971011856816364731951305529 : Int) * 613369398789226425898497067933463097844140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK) = N3.frac (978171168432153951971011856816364731951305529) (1226738797578452851796994135866926195688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1226738797578452851796994135866926195688281250 : Nat) := by decide +kernel
  have hInt17 : ((876723370753 : Int)-1) * 1226738797578452851796994135866926195688281250 < (978171168432153951971011856816364731951305529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (978171168432153951971011856816364731951305529 : Int) * 1099511627776 ≤ (876723370753 : Int) * 1226738797578452851796994135866926195688281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK)) = N3.frac (876723370753) 1099511627776 := root129_rup_cert (876723370753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P07LogUp = N3.frac (876723370753) (1099511627776) := by simp only [q11EdgeS005G033082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (876723370753 : Int) * 1099511627776 = (876723370753 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082P07LogArgument / pow2z q11EdgeS005G033082P07LogK)) = q11EdgeS005G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P07LogY_exact : logCoordinate q11EdgeS005G033082P07LogDown = q11EdgeS005G033082P07LogY := by
  have hBridge1 : q11EdgeS005G033082P07LogDown = N3.frac (3424700667) (4294967296) := by simp only [q11EdgeS005G033082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((3424700667 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-870266629 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P07LogDown - (1 : Rat)) = N3.frac (-870266629) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((3424700667 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (7719667963 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P07LogDown + (1 : Rat)) = N3.frac (7719667963) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-870266629 : Int) * 4294967296 * (7719667963 : Int) = (-870266629 : Int) * 4294967296 * (7719667963 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P07LogDown - (1 : Rat)) / (q11EdgeS005G033082P07LogDown + (1 : Rat))) = N3.frac (-870266629) (7719667963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P07LogDown = ((q11EdgeS005G033082P07LogDown - (1 : Rat)) / (q11EdgeS005G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P07LogDown = N3.frac (-870266629) (7719667963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-870266629 : Int) * 7719667963 = (-870266629 : Int) * 7719667963 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P07LogDown = q11EdgeS005G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P07LogH0 : Rat := ((373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516 : Rat) / 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255)
def q11EdgeS005G033082P07LogH1 : Rat := ((2097017815372692917883674428752644199173461855125624007941443146174167811856294821 : Rat) / 6243011953132441222957095345053624046012242118136736774644999062696987169787450895)
def q11EdgeS005G033082P07LogH2 : Rat := ((21144166976302992321525602720672521112904844913725314063315616 : Rat) / 104760346105687718213233779639049382669972594842320431794852455)
def q11EdgeS005G033082P07LogH3 : Rat := ((50727986478757220533138204474503830158025 : Rat) / 351584465913985363914161057120029940757939)
def q11EdgeS005G033082P07LogH4 : Rat := ((662342284098613475828 : Rat) / 5899734072437888367531)
def q11EdgeS005G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P07LogP1 : Rat := ((757364005551023641 : Rat) / 59593273458968569369)
def q11EdgeS005G033082P07LogP2 : Rat := ((573600236904290968498511462940896881 : Rat) / 3551358241555407716304657142626565058161)
def q11EdgeS005G033082P07LogP3 : Rat := ((434424173006849900604826456096792829476097972174163721 : Rat) / 211637062839773168107542989169796732666611302711758448070409)
def q11EdgeS005G033082P07LogP4 : Rat := ((329017231776658722704571637291183260998881045298814820362386984675528161 : Rat) / 12612145359863517622135546151623482921236852763912599544737371843832297312701921)
def q11EdgeS005G033082P07LogP5 : Rat := ((249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201 : Rat) / 751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849)
def q11EdgeS005G033082P07LogP6 : Rat := ((188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841 : Rat) / 44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281)
theorem q11EdgeS005G033082P07LogH6_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 6 0 = q11EdgeS005G033082P07LogH6 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P07LogH5_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 5 1 = q11EdgeS005G033082P07LogH5 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59593273458968569369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH6)) = q11EdgeS005G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 5 0 q11EdgeS005G033082P07LogH6 q11EdgeS005G033082P07LogH5 q11EdgeS005G033082P07LogH6_exact hBridge32
theorem q11EdgeS005G033082P07LogH4_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 4 2 = q11EdgeS005G033082P07LogH4 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH4 = N3.frac (662342284098613475828) (5899734072437888367531) := by simp only [q11EdgeS005G033082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (655526008048654263059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (1 : Int) * (655526008048654263059 : Int) = (757364005551023641 : Int) * 59593273458968569369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH5) = N3.frac (757364005551023641) (655526008048654263059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (655526008048654263059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5899734072437888367531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 655526008048654263059 + (757364005551023641 : Int) * 9) * (5899734072437888367531 : Int) = (662342284098613475828 : Int) * 9 * 655526008048654263059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH5)) = N3.frac (662342284098613475828) (5899734072437888367531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5899734072437888367531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5899734072437888367531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (662342284098613475828 : Int) * 5899734072437888367531 = (662342284098613475828 : Int) * 5899734072437888367531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH5)) = q11EdgeS005G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 4 1 q11EdgeS005G033082P07LogH5 q11EdgeS005G033082P07LogH4 q11EdgeS005G033082P07LogH5_exact hBridge32
theorem q11EdgeS005G033082P07LogH3_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 3 3 = q11EdgeS005G033082P07LogH3 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH3 = N3.frac (50727986478757220533138204474503830158025) (351584465913985363914161057120029940757939) := by simp only [q11EdgeS005G033082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH4 = N3.frac (662342284098613475828) (5899734072437888367531) := by simp only [q11EdgeS005G033082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5899734072437888367531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (662342284098613475828 : Int) * (351584465913985363914161057120029940757939 : Int) = (501634205330739973972339171642410049748 : Int) * 59593273458968569369 * 5899734072437888367531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH4) = N3.frac (501634205330739973972339171642410049748) (351584465913985363914161057120029940757939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 351584465913985363914161057120029940757939 + (501634205330739973972339171642410049748 : Int) * 7) * (351584465913985363914161057120029940757939 : Int) = (50727986478757220533138204474503830158025 : Int) * 7 * 351584465913985363914161057120029940757939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH4)) = N3.frac (50727986478757220533138204474503830158025) (351584465913985363914161057120029940757939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50727986478757220533138204474503830158025 : Int) * 351584465913985363914161057120029940757939 = (50727986478757220533138204474503830158025 : Int) * 351584465913985363914161057120029940757939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH4)) = q11EdgeS005G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 3 2 q11EdgeS005G033082P07LogH4 q11EdgeS005G033082P07LogH3 q11EdgeS005G033082P07LogH4_exact hBridge32
theorem q11EdgeS005G033082P07LogH2_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 2 4 = q11EdgeS005G033082P07LogH2 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH2 = N3.frac (21144166976302992321525602720672521112904844913725314063315616) (104760346105687718213233779639049382669972594842320431794852455) := by simp only [q11EdgeS005G033082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH3 = N3.frac (50727986478757220533138204474503830158025) (351584465913985363914161057120029940757939) := by simp only [q11EdgeS005G033082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351584465913985363914161057120029940757939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20952069221137543642646755927809876533994518968464086358970491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (50727986478757220533138204474503830158025 : Int) * (20952069221137543642646755927809876533994518968464086358970491 : Int) = (38419551033089735775769358572528915782065189052245540869025 : Int) * 59593273458968569369 * 351584465913985363914161057120029940757939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH3) = N3.frac (38419551033089735775769358572528915782065189052245540869025) (20952069221137543642646755927809876533994518968464086358970491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20952069221137543642646755927809876533994518968464086358970491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104760346105687718213233779639049382669972594842320431794852455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20952069221137543642646755927809876533994518968464086358970491 + (38419551033089735775769358572528915782065189052245540869025 : Int) * 5) * (104760346105687718213233779639049382669972594842320431794852455 : Int) = (21144166976302992321525602720672521112904844913725314063315616 : Int) * 5 * 20952069221137543642646755927809876533994518968464086358970491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH3)) = N3.frac (21144166976302992321525602720672521112904844913725314063315616) (104760346105687718213233779639049382669972594842320431794852455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104760346105687718213233779639049382669972594842320431794852455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104760346105687718213233779639049382669972594842320431794852455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21144166976302992321525602720672521112904844913725314063315616 : Int) * 104760346105687718213233779639049382669972594842320431794852455 = (21144166976302992321525602720672521112904844913725314063315616 : Int) * 104760346105687718213233779639049382669972594842320431794852455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH3)) = q11EdgeS005G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 2 3 q11EdgeS005G033082P07LogH3 q11EdgeS005G033082P07LogH2 q11EdgeS005G033082P07LogH3_exact hBridge32
theorem q11EdgeS005G033082P07LogH1_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 1 5 = q11EdgeS005G033082P07LogH1 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH1 = N3.frac (2097017815372692917883674428752644199173461855125624007941443146174167811856294821) (6243011953132441222957095345053624046012242118136736774644999062696987169787450895) := by simp only [q11EdgeS005G033082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH2 = N3.frac (21144166976302992321525602720672521112904844913725314063315616) (104760346105687718213233779639049382669972594842320431794852455) := by simp only [q11EdgeS005G033082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104760346105687718213233779639049382669972594842320431794852455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (21144166976302992321525602720672521112904844913725314063315616 : Int) * (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) = (16013830995212510231309313734769517169381149080045083059776791941838755260477856 : Int) * 59593273458968569369 * 104760346105687718213233779639049382669972594842320431794852455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH2) = N3.frac (16013830995212510231309313734769517169381149080045083059776791941838755260477856) (6243011953132441222957095345053624046012242118136736774644999062696987169787450895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6243011953132441222957095345053624046012242118136736774644999062696987169787450895 + (16013830995212510231309313734769517169381149080045083059776791941838755260477856 : Int) * 3) * (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) = (2097017815372692917883674428752644199173461855125624007941443146174167811856294821 : Int) * 3 * 6243011953132441222957095345053624046012242118136736774644999062696987169787450895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH2)) = N3.frac (2097017815372692917883674428752644199173461855125624007941443146174167811856294821) (6243011953132441222957095345053624046012242118136736774644999062696987169787450895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2097017815372692917883674428752644199173461855125624007941443146174167811856294821 : Int) * 6243011953132441222957095345053624046012242118136736774644999062696987169787450895 = (2097017815372692917883674428752644199173461855125624007941443146174167811856294821 : Int) * 6243011953132441222957095345053624046012242118136736774644999062696987169787450895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH2)) = q11EdgeS005G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 1 4 q11EdgeS005G033082P07LogH2 q11EdgeS005G033082P07LogH1 q11EdgeS005G033082P07LogH2_exact hBridge32
theorem q11EdgeS005G033082P07LogH0_exact : hsum (q11EdgeS005G033082P07LogY ^ 2) 0 6 = q11EdgeS005G033082P07LogH0 := by
  have hBridge1 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge8 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P07LogH0 = N3.frac (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516) (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255) := by simp only [q11EdgeS005G033082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P07LogH1 = N3.frac (2097017815372692917883674428752644199173461855125624007941443146174167811856294821) (6243011953132441222957095345053624046012242118136736774644999062696987169787450895) := by simp only [q11EdgeS005G033082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6243011953132441222957095345053624046012242118136736774644999062696987169787450895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (757364005551023641 : Int) * (2097017815372692917883674428752644199173461855125624007941443146174167811856294821 : Int) * (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) = (1588205812362519667792042813063366063215907855318762518764619039919175078728955097927376646036863261 : Int) * 59593273458968569369 * 6243011953132441222957095345053624046012242118136736774644999062696987169787450895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH1) = N3.frac (1588205812362519667792042813063366063215907855318762518764619039919175078728955097927376646036863261) (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 + (1588205812362519667792042813063366063215907855318762518764619039919175078728955097927376646036863261 : Int) * 1) * (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) = (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516 : Int) * 1 * 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH1)) = N3.frac (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516) (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516 : Int) * 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 = (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516 : Int) * 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P07LogY ^ 2) * q11EdgeS005G033082P07LogH1)) = q11EdgeS005G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 0 5 q11EdgeS005G033082P07LogH1 q11EdgeS005G033082P07LogH0 q11EdgeS005G033082P07LogH1_exact hBridge32
theorem q11EdgeS005G033082P07LogP0_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P07LogP0 := by
  have hBridge1 : q11EdgeS005G033082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P07LogP1_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P07LogP1 := by
  have hBridge1 : q11EdgeS005G033082P07LogP1 = N3.frac (757364005551023641) (59593273458968569369) := by simp only [q11EdgeS005G033082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (757364005551023641 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 1 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP0 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (757364005551023641 : Int) * 59593273458968569369 = (757364005551023641 : Int) * 59593273458968569369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP0 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 0 q11EdgeS005G033082P07LogP0 q11EdgeS005G033082P07LogP1 q11EdgeS005G033082P07LogP0_exact hBridge19
theorem q11EdgeS005G033082P07LogP2_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P07LogP2 := by
  have hBridge1 : q11EdgeS005G033082P07LogP2 = N3.frac (573600236904290968498511462940896881) (3551358241555407716304657142626565058161) := by simp only [q11EdgeS005G033082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP1 = N3.frac (757364005551023641) (59593273458968569369) := by simp only [q11EdgeS005G033082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3551358241555407716304657142626565058161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (757364005551023641 : Int) * (757364005551023641 : Int) * (3551358241555407716304657142626565058161 : Int) = (573600236904290968498511462940896881 : Int) * 59593273458968569369 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP1 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (573600236904290968498511462940896881) (3551358241555407716304657142626565058161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3551358241555407716304657142626565058161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3551358241555407716304657142626565058161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (573600236904290968498511462940896881 : Int) * 3551358241555407716304657142626565058161 = (573600236904290968498511462940896881 : Int) * 3551358241555407716304657142626565058161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP1 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 1 q11EdgeS005G033082P07LogP1 q11EdgeS005G033082P07LogP2 q11EdgeS005G033082P07LogP1_exact hBridge19
theorem q11EdgeS005G033082P07LogP3_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P07LogP3 := by
  have hBridge1 : q11EdgeS005G033082P07LogP3 = N3.frac (434424173006849900604826456096792829476097972174163721) (211637062839773168107542989169796732666611302711758448070409) := by simp only [q11EdgeS005G033082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP2 = N3.frac (573600236904290968498511462940896881) (3551358241555407716304657142626565058161) := by simp only [q11EdgeS005G033082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (3551358241555407716304657142626565058161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (211637062839773168107542989169796732666611302711758448070409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (573600236904290968498511462940896881 : Int) * (757364005551023641 : Int) * (211637062839773168107542989169796732666611302711758448070409 : Int) = (434424173006849900604826456096792829476097972174163721 : Int) * 3551358241555407716304657142626565058161 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP2 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (434424173006849900604826456096792829476097972174163721) (211637062839773168107542989169796732666611302711758448070409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211637062839773168107542989169796732666611302711758448070409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (211637062839773168107542989169796732666611302711758448070409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (434424173006849900604826456096792829476097972174163721 : Int) * 211637062839773168107542989169796732666611302711758448070409 = (434424173006849900604826456096792829476097972174163721 : Int) * 211637062839773168107542989169796732666611302711758448070409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP2 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 2 q11EdgeS005G033082P07LogP2 q11EdgeS005G033082P07LogP3 q11EdgeS005G033082P07LogP2_exact hBridge19
theorem q11EdgeS005G033082P07LogP4_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P07LogP4 := by
  have hBridge1 : q11EdgeS005G033082P07LogP4 = N3.frac (329017231776658722704571637291183260998881045298814820362386984675528161) (12612145359863517622135546151623482921236852763912599544737371843832297312701921) := by simp only [q11EdgeS005G033082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP3 = N3.frac (434424173006849900604826456096792829476097972174163721) (211637062839773168107542989169796732666611302711758448070409) := by simp only [q11EdgeS005G033082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (211637062839773168107542989169796732666611302711758448070409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12612145359863517622135546151623482921236852763912599544737371843832297312701921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (434424173006849900604826456096792829476097972174163721 : Int) * (757364005551023641 : Int) * (12612145359863517622135546151623482921236852763912599544737371843832297312701921 : Int) = (329017231776658722704571637291183260998881045298814820362386984675528161 : Int) * 211637062839773168107542989169796732666611302711758448070409 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP3 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (329017231776658722704571637291183260998881045298814820362386984675528161) (12612145359863517622135546151623482921236852763912599544737371843832297312701921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12612145359863517622135546151623482921236852763912599544737371843832297312701921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12612145359863517622135546151623482921236852763912599544737371843832297312701921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (329017231776658722704571637291183260998881045298814820362386984675528161 : Int) * 12612145359863517622135546151623482921236852763912599544737371843832297312701921 = (329017231776658722704571637291183260998881045298814820362386984675528161 : Int) * 12612145359863517622135546151623482921236852763912599544737371843832297312701921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP3 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 3 q11EdgeS005G033082P07LogP3 q11EdgeS005G033082P07LogP4 q11EdgeS005G033082P07LogP3_exact hBridge19
theorem q11EdgeS005G033082P07LogP5_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P07LogP5 := by
  have hBridge1 : q11EdgeS005G033082P07LogP5 = N3.frac (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201) (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849) := by simp only [q11EdgeS005G033082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP4 = N3.frac (329017231776658722704571637291183260998881045298814820362386984675528161) (12612145359863517622135546151623482921236852763912599544737371843832297312701921) := by simp only [q11EdgeS005G033082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (12612145359863517622135546151623482921236852763912599544737371843832297312701921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (329017231776658722704571637291183260998881045298814820362386984675528161 : Int) * (757364005551023641 : Int) * (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 : Int) = (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201 : Int) * 12612145359863517622135546151623482921236852763912599544737371843832297312701921 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP4 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201) (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201 : Int) * 751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 = (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201 : Int) * 751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP4 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 4 q11EdgeS005G033082P07LogP4 q11EdgeS005G033082P07LogP5 q11EdgeS005G033082P07LogP4_exact hBridge19
theorem q11EdgeS005G033082P07LogP6_exact : (q11EdgeS005G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P07LogP6 := by
  have hBridge1 : q11EdgeS005G033082P07LogP6 = N3.frac (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841) (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281) := by simp only [q11EdgeS005G033082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P07LogP5 = N3.frac (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201) (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849) := by simp only [q11EdgeS005G033082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge10 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge9.trans hBridge8
  have hInt11 : (751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (249185808553679788751034195227340336664592026659953544609451833374575049252165535872254201 : Int) * (757364005551023641 : Int) * (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 : Int) = (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841 : Int) * 751599027334608160886664800945269954748208777525731313862269237593923727965703129744896913308057849 * 59593273458968569369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P07LogP5 * (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841) (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841 : Int) * 44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 = (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841 : Int) * 44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P07LogP5 * (q11EdgeS005G033082P07LogY ^ 2)) = q11EdgeS005G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07LogY ^ 2) 5 q11EdgeS005G033082P07LogP5 q11EdgeS005G033082P07LogP6 q11EdgeS005G033082P07LogP5_exact hBridge19
def q11EdgeS005G033082P07LogPositive : QI := ⟨((513161110313 : Rat) / 1099511627776), ((513161110317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P07LogPositive_exact : logPos q11EdgeS005G033082P07LogArgument q11EdgeS005G033082P07LogK = q11EdgeS005G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P07LogArgument q11EdgeS005G033082P07LogK q11EdgeS005G033082P07LogDown q11EdgeS005G033082P07LogUp q11EdgeS005G033082P07LogY q11EdgeS005G033082P07LogH0 q11EdgeS005G033082P07LogP6 q11EdgeS005G033082P07LogPositive
    q11EdgeS005G033082P07LogDown_exact q11EdgeS005G033082P07LogUp_exact q11EdgeS005G033082P07LogY_exact q11EdgeS005G033082P07LogH0_exact q11EdgeS005G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07LogDown = N3.frac (3424700667) (4294967296) := by simp only [q11EdgeS005G033082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P07LogUp = N3.frac (876723370753) (1099511627776) := by simp only [q11EdgeS005G033082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P07LogY = N3.frac (-870266629) (7719667963) := by simp only [q11EdgeS005G033082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P07LogH0 = N3.frac (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516) (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255) := by simp only [q11EdgeS005G033082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P07LogP6 = N3.frac (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841) (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281) := by simp only [q11EdgeS005G033082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (4294967296 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 4294967296 < (3424700667 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (7719667963 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-870266629 : Int) * 1 < (0 : Int) * 7719667963 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P07LogY) = N3.frac (870266629) (7719667963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-870266629) (7719667963))
  have hInt18 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-870266629 : Int) * (373629724342993559306691119280971993663579252730555762880587891648911420421752004321651348733525498516 : Int) * (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) = (-325157480698176244626545657520888400769012476348159809058612554003515393370039875074996950975628654879063822564 : Int) * 7719667963 * 372041518530631039638899076467908627600363344875237000361823272608992245343023049223723972087488635255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0) = N3.frac (-325157480698176244626545657520888400769012476348159809058612554003515393370039875074996950975628654879063822564) (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-325157480698176244626545657520888400769012476348159809058612554003515393370039875074996950975628654879063822564 : Int) * (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) = (-650314961396352489253091315041776801538024952696319618117225108007030786740079750149993901951257309758127645128 : Int) * 1 * 2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) = N3.frac (-650314961396352489253091315041776801538024952696319618117225108007030786740079750149993901951257309758127645128) (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (345765829937650759555010048338694248574978848986895306240373997923315933557038788186377830655174930205521616643123568684869898603 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (870266629 : Int) * (188724362092685453810814787135036067644017654057338483969097272420716896714876005637864190758480625712565841 : Int) * (345765829937650759555010048338694248574978848986895306240373997923315933557038788186377830655174930205521616643123568684869898603 : Int) = (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 7719667963 * 44790246367446096794643970406566856711707361938371921947956195784286989748219406439563964268805550724633105135421427281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) = N3.frac (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989) (345765829937650759555010048338694248574978848986895306240373997923315933557038788186377830655174930205521616643123568684869898603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (7719667963 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-870266629 : Int) * (-870266629 : Int) * (59593273458968569369 : Int) = (757364005551023641 : Int) * 7719667963 * 7719667963 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) = N3.frac (757364005551023641) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P07LogY ^ 2) = (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogY) := pow_two q11EdgeS005G033082P07LogY
  have hBridge39 : (q11EdgeS005G033082P07LogY ^ 2) = N3.frac (757364005551023641) (59593273458968569369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 59593273458968569369 - (757364005551023641 : Int) * 1) * (59593273458968569369 : Int) = (58835909453417545728 : Int) * 1 * 59593273458968569369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2)) = N3.frac (58835909453417545728) (59593273458968569369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (345765829937650759555010048338694248574978848986895306240373997923315933557038788186377830655174930205521616643123568684869898603 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59593273458968569369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (341371532079108762296741909001722340166544295994082835468068836791648961867796451409491707342582547596224419602234938238315790336 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (58835909453417545728 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 59593273458968569369 * (341371532079108762296741909001722340166544295994082835468068836791648961867796451409491707342582547596224419602234938238315790336 : Int) = (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 345765829937650759555010048338694248574978848986895306240373997923315933557038788186377830655174930205521616643123568684869898603 * (58835909453417545728 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))) = N3.frac (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989) (341371532079108762296741909001722340166544295994082835468068836791648961867796451409491707342582547596224419602234938238315790336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (341371532079108762296741909001722340166544295994082835468068836791648961867796451409491707342582547596224419602234938238315790336 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * (170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 : Int) = (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 1 * 341371532079108762296741909001722340166544295994082835468068836791648961867796451409491707342582547596224419602234938238315790336 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2)))) = N3.frac (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989) (170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((876723370753 : Int) * 4294967296 - (3424700667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (876723370752 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3424700667 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 4294967296 * (876723370752 : Int) = (1 : Int) * 1099511627776 * (3424700667 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) / q11EdgeS005G033082P07LogDown) = N3.frac (1) (876723370752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-650314961396352489253091315041776801538024952696319618117225108007030786740079750149993901951257309758127645128 : Int) * 170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 - (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565) * (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) = (-6376978697513519974236009849449881875929118350104188478350530597665241109715600794770737680364071163805008956985513674983273367049 : Int) * 2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 * 170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) = N3.frac (-6376978697513519974236009849449881875929118350104188478350530597665241109715600794770737680364071163805008956985513674983273367049) (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6376978697513519974236009849449881875929118350104188478350530597665241109715600794770737680364071163805008956985513674983273367049 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) * (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Int) = (1253531483523530104383485060520369763810540409389908453708499936990517430859129644550684333180478289844948893697668222102984474238465308020924999 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogK : Rat) * L2.lo)) = N3.frac (1253531483523530104383485060520369763810540409389908453708499936990517430859129644550684333180478289844948893697668222102984474238465308020924999) (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-650314961396352489253091315041776801538024952696319618117225108007030786740079750149993901951257309758127645128 : Int) * 170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 + (164240514408576755445272988543360406381975215812968135155756823442671963467396315579449064051195887300685397387619989 : Int) * 2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565) * (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) = (-6376978697459320604481179520152941789709809415998136657132251113063841357979519046826496896222852972668114314176287493845358770679 : Int) * 2872036991506783270873792289199601430097822480592887303725386525827452862089970978662953966878892250704615835565 * 170685766039554381148370954500861170083272147997041417734034418395824480933898225704745853671291273798112209801117469119157895168 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) = N3.frac (-6376978697459320604481179520152941789709809415998136657132251113063841357979519046826496896222852972668114314176287493845358770679) (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (876723370752 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6376978697459320604481179520152941789709809415998136657132251113063841357979519046826496896222852972668114314176287493845358770679 : Int) * 876723370752 + (1 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) * (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) = (-6376978697427197414503513207885851041726451962460363277874542660825002415027987876561762459861013126067858300089089165798495779319 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 * 876723370752 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) / q11EdgeS005G033082P07LogDown)) = N3.frac (-6376978697427197414503513207885851041726451962460363277874542660825002415027987876561762459861013126067858300089089165798495779319) (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6376978697427197414503513207885851041726451962460363277874542660825002415027987876561762459861013126067858300089089165798495779319 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720) * (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Int) = (1253531483531762465200503549686682678381553630666808487043206037574523790780940614594275475821274116277981284554619703861241968435088574470344121 : Int) * 28163151396526472889481207492642093063739904419511833926115679035311039354093207241283065855763060176688514617184382404661052702720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) / q11EdgeS005G033082P07LogDown)) + ((q11EdgeS005G033082P07LogK : Rat) * L2.hi)) = N3.frac (1253531483531762465200503549686682678381553630666808487043206037574523790780940614594275475821274116277981284554619703861241968435088574470344121) (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (513161110313 : Int) * 2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 ≤ (1253531483523530104383485060520369763810540409389908453708499936990517430859129644550684333180478289844948893697668222102984474238465308020924999 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1253531483523530104383485060520369763810540409389908453708499936990517430859129644550684333180478289844948893697668222102984474238465308020924999 : Int) * 1099511627776 < ((513161110313 : Int)+1) * 2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogK : Rat) * L2.lo))) = N3.frac (513161110313) 1099511627776 := root129_rdn_cert (513161110313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((513161110317 : Int)-1) * 2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 < (1253531483531762465200503549686682678381553630666808487043206037574523790780940614594275475821274116277981284554619703861241968435088574470344121 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1253531483531762465200503549686682678381553630666808487043206037574523790780940614594275475821274116277981284554619703861241968435088574470344121 : Int) * 1099511627776 ≤ (513161110317 : Int) * 2685847415592810906360741376175126367925634805632766144382064727336028991135903095367724023414903657597400151937902679887872000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) / q11EdgeS005G033082P07LogDown)) + ((q11EdgeS005G033082P07LogK : Rat) * L2.hi))) = N3.frac (513161110317) 1099511627776 := root129_rup_cert (513161110317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P07LogPositive.lo = N3.frac (513161110313) (1099511627776) := by simp only [q11EdgeS005G033082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P07LogPositive.hi = N3.frac (513161110317) (1099511627776) := by simp only [q11EdgeS005G033082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (513161110313 : Int) * 1099511627776 = (513161110313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogK : Rat) * L2.lo))) = q11EdgeS005G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (513161110317 : Int) * 1099511627776 = (513161110317 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P07LogY * q11EdgeS005G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P07LogY) * q11EdgeS005G033082P07LogP6) / ((1 : Rat) - (q11EdgeS005G033082P07LogY ^ 2))))) + ((q11EdgeS005G033082P07LogUp - q11EdgeS005G033082P07LogDown) / q11EdgeS005G033082P07LogDown)) + ((q11EdgeS005G033082P07LogK : Rat) * L2.hi))) = q11EdgeS005G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P07LogValue : QI := ⟨((513161110313 : Rat) / 1099511627776), ((513161110317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G033082P07LogValue_exact : logI q11EdgeS005G033082P07LogArgument = q11EdgeS005G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P07LogArgument q11EdgeS005G033082P07LogK q11EdgeS005G033082P07LogPositive q11EdgeS005G033082P07LogValue q11EdgeS005G033082P07LogK_exact q11EdgeS005G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07LogArgument = N3.frac (978171168432153951971011856816364731951305529) (613369398789226425898497067933463097844140625) := by simp only [q11EdgeS005G033082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (613369398789226425898497067933463097844140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 613369398789226425898497067933463097844140625 < (978171168432153951971011856816364731951305529 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P07LogPositive.lo = N3.frac (513161110313) (1099511627776) := by simp only [q11EdgeS005G033082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P07LogPositive.hi = N3.frac (513161110317) (1099511627776) := by simp only [q11EdgeS005G033082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P07LogValue.lo = N3.frac (513161110313) (1099511627776) := by simp only [q11EdgeS005G033082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P07LogValue.hi = N3.frac (513161110317) (1099511627776) := by simp only [q11EdgeS005G033082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (513161110313 : Int) * 1099511627776 = (513161110313 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P07LogPositive.lo = q11EdgeS005G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (513161110317 : Int) * 1099511627776 = (513161110317 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P07LogPositive.hi = q11EdgeS005G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P07AtanMagnitude : Rat := ((29984105175962600107477 : Rat) / 8895201247243750000000)
def q11EdgeS005G033082P07AtanReduced : Rat := ((8895201247243750000000 : Rat) / 29984105175962600107477)
def q11EdgeS005G033082P07AtanRatio : Rat := ((5596699813012399892523 : Rat) / 128831621951094150429908)
def q11EdgeS005G033082P07AtanDown : Rat := ((11941238549 : Rat) / 274877906944)
def q11EdgeS005G033082P07AtanUp : Rat := ((47764954197 : Rat) / 1099511627776)
def q11EdgeS005G033082P07AtanIndex : Nat := 1
theorem q11EdgeS005G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P07AtanArgument = q11EdgeS005G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P07AtanArgument = N3.frac (-29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8895201247243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-29984105175962600107477 : Int) * 1 < (0 : Int) * 8895201247243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P07AtanArgument) = N3.frac (29984105175962600107477) (8895201247243750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-29984105175962600107477) (8895201247243750000000))
  have hBridge8 : q11EdgeS005G033082P07AtanMagnitude = N3.frac (29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (29984105175962600107477 : Int) * 8895201247243750000000 = (29984105175962600107477 : Int) * 8895201247243750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P07AtanArgument) = q11EdgeS005G033082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P07AtanMagnitude = q11EdgeS005G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P07AtanMagnitude = N3.frac (29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8895201247243750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8895201247243750000000 < (29984105175962600107477 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8895201247243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8895201247243750000000 * (29984105175962600107477 : Int) = (8895201247243750000000 : Int) * 1 * (29984105175962600107477 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P07AtanMagnitude) = N3.frac (8895201247243750000000) (29984105175962600107477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P07AtanReduced = N3.frac (8895201247243750000000) (29984105175962600107477) := by simp only [q11EdgeS005G033082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8895201247243750000000 : Int) * 29984105175962600107477 = (8895201247243750000000 : Int) * 29984105175962600107477 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P07AtanMagnitude) = q11EdgeS005G033082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P07AtanIndex_exact : atIdx q11EdgeS005G033082P07AtanReduced = q11EdgeS005G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P07AtanReduced = N3.frac (8895201247243750000000) (29984105175962600107477) := by simp only [q11EdgeS005G033082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (29984105175962600107477 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 29984105175962600107477 ≤ (8895201247243750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (29984105175962600107477 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8895201247243750000000 : Int) * 8 < (3 : Int) * 29984105175962600107477 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082P07AtanIndex]
theorem q11EdgeS005G033082P07AtanRatio_exact : (q11EdgeS005G033082P07AtanReduced - (q11EdgeS005G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P07AtanReduced * ((q11EdgeS005G033082P07AtanIndex : Rat) / 4)) = q11EdgeS005G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P07AtanReduced = N3.frac (8895201247243750000000) (29984105175962600107477) := by simp only [q11EdgeS005G033082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119936420703850400429908 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8895201247243750000000 : Int) * 4 - (1 : Int) * 29984105175962600107477) * (119936420703850400429908 : Int) = (5596699813012399892523 : Int) * 29984105175962600107477 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P07AtanReduced - ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (5596699813012399892523) (119936420703850400429908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8895201247243750000000 : Int) * (1 : Int) * (29984105175962600107477 : Int) = (2223800311810937500000 : Int) * 29984105175962600107477 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P07AtanReduced * ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2223800311810937500000) (29984105175962600107477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29984105175962600107477 + (2223800311810937500000 : Int) * 1) * (29984105175962600107477 : Int) = (32207905487773537607477 : Int) * 1 * 29984105175962600107477 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P07AtanReduced * ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32207905487773537607477) (29984105175962600107477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119936420703850400429908 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29984105175962600107477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128831621951094150429908 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32207905487773537607477 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5596699813012399892523 : Int) * 29984105175962600107477 * (128831621951094150429908 : Int) = (5596699813012399892523 : Int) * 119936420703850400429908 * (32207905487773537607477 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P07AtanReduced - ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P07AtanReduced * ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5596699813012399892523) (128831621951094150429908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P07AtanRatio = N3.frac (5596699813012399892523) (128831621951094150429908) := by simp only [q11EdgeS005G033082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (128831621951094150429908 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (128831621951094150429908 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5596699813012399892523 : Int) * 128831621951094150429908 = (5596699813012399892523 : Int) * 128831621951094150429908 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P07AtanReduced - ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P07AtanReduced * ((q11EdgeS005G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P07AtanDown_exact : rdn q11EdgeS005G033082P07AtanRatio = q11EdgeS005G033082P07AtanDown := by
  have hBridge1 : q11EdgeS005G033082P07AtanRatio = N3.frac (5596699813012399892523) (128831621951094150429908) := by simp only [q11EdgeS005G033082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (128831621951094150429908 : Nat) := by decide +kernel
  have hInt3 : (47764954196 : Int) * 128831621951094150429908 ≤ (5596699813012399892523 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5596699813012399892523 : Int) * 1099511627776 < ((47764954196 : Int)+1) * 128831621951094150429908 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P07AtanRatio) = N3.frac (47764954196) 1099511627776 := root129_rdn_cert (47764954196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47764954196 : Int) * 274877906944 = (11941238549 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P07AtanRatio) = q11EdgeS005G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P07AtanUp_exact : rup q11EdgeS005G033082P07AtanRatio = q11EdgeS005G033082P07AtanUp := by
  have hBridge1 : q11EdgeS005G033082P07AtanRatio = N3.frac (5596699813012399892523) (128831621951094150429908) := by simp only [q11EdgeS005G033082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (128831621951094150429908 : Nat) := by decide +kernel
  have hInt3 : ((47764954197 : Int)-1) * 128831621951094150429908 < (5596699813012399892523 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5596699813012399892523 : Int) * 1099511627776 ≤ (47764954197 : Int) * 128831621951094150429908 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P07AtanRatio) = N3.frac (47764954197) 1099511627776 := root129_rup_cert (47764954197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P07AtanUp = N3.frac (47764954197) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47764954197 : Int) * 1099511627776 = (47764954197 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P07AtanRatio) = q11EdgeS005G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P07AtanH0 : Rat := ((8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G033082P07AtanH1 : Rat := ((37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G033082P07AtanH2 : Rat := ((298529517955984865015842474998669117054656401996634581101814588004435533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G033082P07AtanH3 : Rat := ((564361766513189345203285186891927828902040881295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G033082P07AtanH4 : Rat := ((829853162382300444981887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P07AtanP1 : Rat := ((142593178084123625401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G033082P07AtanP2 : Rat := ((20332814436130594188697013106607772410801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G033082P07AtanP3 : Rat := ((2899320629842609513367733923424350106424695639699286010356201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G033082P07AtanP4 : Rat := ((413423342894120692906409727090352874794125616462209735957132413219142859501461601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G033082P07AtanP5 : Rat := ((58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G033082P07AtanP6 : Rat := ((8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G033082P07AtanH6_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 6 0 = q11EdgeS005G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P07AtanH5_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 5 1 = q11EdgeS005G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-142593178084123625401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH6)) = q11EdgeS005G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 5 0 q11EdgeS005G033082P07AtanH6 q11EdgeS005G033082P07AtanH5 q11EdgeS005G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24241e6671ee12e9 : q11EdgeS005G033082P07AtanH4 = N3.frac (829853162382300444981887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanH4_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 4 2 = q11EdgeS005G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH4 = N3.frac (829853162382300444981887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_24241e6671ee12e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142593178084123625401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-142593178084123625401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH5) = N3.frac (-142593178084123625401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-142593178084123625401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829853162382300444981887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH5)) = N3.frac (829853162382300444981887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829853162382300444981887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829853162382300444981887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH5)) = q11EdgeS005G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 4 1 q11EdgeS005G033082P07AtanH5 q11EdgeS005G033082P07AtanH4 q11EdgeS005G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af0a0fd313b6990b : q11EdgeS005G033082P07AtanH3 = N3.frac (564361766513189345203285186891927828902040881295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanH3_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 3 3 = q11EdgeS005G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH3 = N3.frac (564361766513189345203285186891927828902040881295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af0a0fd313b6990b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH4 = N3.frac (829853162382300444981887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_24241e6671ee12e9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-142593178084123625401 : Int) * (829853162382300444981887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-118331399767252527970865287153177872218111687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH4) = N3.frac (-118331399767252527970865287153177872218111687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-118331399767252527970865287153177872218111687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564361766513189345203285186891927828902040881295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH4)) = N3.frac (564361766513189345203285186891927828902040881295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564361766513189345203285186891927828902040881295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564361766513189345203285186891927828902040881295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH4)) = q11EdgeS005G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 3 2 q11EdgeS005G033082P07AtanH4 q11EdgeS005G033082P07AtanH3 q11EdgeS005G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bdbeaf0806b553c : q11EdgeS005G033082P07AtanH2 = N3.frac (298529517955984865015842474998669117054656401996634581101814588004435533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanH2_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 2 4 = q11EdgeS005G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH2 = N3.frac (298529517955984865015842474998669117054656401996634581101814588004435533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5bdbeaf0806b553c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH3 = N3.frac (564361766513189345203285186891927828902040881295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af0a0fd313b6990b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142593178084123625401 : Int) * (564361766513189345203285186891927828902040881295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-80474137876285805485077657240909570926451072099057313732448487774295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH3) = N3.frac (-80474137876285805485077657240909570926451072099057313732448487774295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-80474137876285805485077657240909570926451072099057313732448487774295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298529517955984865015842474998669117054656401996634581101814588004435533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH3)) = N3.frac (298529517955984865015842474998669117054656401996634581101814588004435533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298529517955984865015842474998669117054656401996634581101814588004435533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298529517955984865015842474998669117054656401996634581101814588004435533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH3)) = q11EdgeS005G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 2 3 q11EdgeS005G033082P07AtanH3 q11EdgeS005G033082P07AtanH2 q11EdgeS005G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3dc36fa95f7dd362 : q11EdgeS005G033082P07AtanH1 = N3.frac (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanH1_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 1 5 = q11EdgeS005G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH1 = N3.frac (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3dc36fa95f7dd362
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH2 = N3.frac (298529517955984865015842474998669117054656401996634581101814588004435533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5bdbeaf0806b553c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142593178084123625401 : Int) * (298529517955984865015842474998669117054656401996634581101814588004435533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-42568272717265331362180372848064057468490204835399005828337839633604744989236156904545773733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH2) = N3.frac (-42568272717265331362180372848064057468490204835399005828337839633604744989236156904545773733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-42568272717265331362180372848064057468490204835399005828337839633604744989236156904545773733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH2)) = N3.frac (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH2)) = q11EdgeS005G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 1 4 q11EdgeS005G033082P07AtanH2 q11EdgeS005G033082P07AtanH1 q11EdgeS005G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23961e03a40a0d9a : q11EdgeS005G033082P07AtanH0 = N3.frac (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanH0_exact : hsum (-q11EdgeS005G033082P07AtanDown ^ 2) 0 6 = q11EdgeS005G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge8 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (-142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P07AtanH0 = N3.frac (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_23961e03a40a0d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P07AtanH1 = N3.frac (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3dc36fa95f7dd362
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142593178084123625401 : Int) * (37601856569944037542878695948957244358762645710111102905927537664435361674637226173364637734747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5361768230171704091862487493648147152431993240494578156030308692235746517699202882859976704594135224543925829508547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH1) = N3.frac (-5361768230171704091862487493648147152431993240494578156030308692235746517699202882859976704594135224543925829508547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5361768230171704091862487493648147152431993240494578156030308692235746517699202882859976704594135224543925829508547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH1)) = N3.frac (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P07AtanDown ^ 2)) * q11EdgeS005G033082P07AtanH1)) = q11EdgeS005G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P07AtanDown ^ 2) 0 5 q11EdgeS005G033082P07AtanH1 q11EdgeS005G033082P07AtanH0 q11EdgeS005G033082P07AtanH1_exact hBridge33
theorem q11EdgeS005G033082P07AtanP0_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae856dc04b888c15 : q11EdgeS005G033082P07AtanP1 = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP1_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP1 = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae856dc04b888c15
  have hBridge2 : q11EdgeS005G033082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP0 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142593178084123625401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (142593178084123625401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP0 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 0 q11EdgeS005G033082P07AtanP0 q11EdgeS005G033082P07AtanP1 q11EdgeS005G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb6d673cd6dfbdbe : q11EdgeS005G033082P07AtanP2 = N3.frac (20332814436130594188697013106607772410801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP2_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP2 = N3.frac (20332814436130594188697013106607772410801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb6d673cd6dfbdbe
  have hBridge2 : q11EdgeS005G033082P07AtanP1 = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae856dc04b888c15
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142593178084123625401 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (20332814436130594188697013106607772410801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP1 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (20332814436130594188697013106607772410801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20332814436130594188697013106607772410801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (20332814436130594188697013106607772410801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP1 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 1 q11EdgeS005G033082P07AtanP1 q11EdgeS005G033082P07AtanP2 q11EdgeS005G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b7d144a5fc5a9c2 : q11EdgeS005G033082P07AtanP3 = N3.frac (2899320629842609513367733923424350106424695639699286010356201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP3_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP3 = N3.frac (2899320629842609513367733923424350106424695639699286010356201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5b7d144a5fc5a9c2
  have hBridge2 : q11EdgeS005G033082P07AtanP2 = N3.frac (20332814436130594188697013106607772410801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb6d673cd6dfbdbe
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20332814436130594188697013106607772410801 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2899320629842609513367733923424350106424695639699286010356201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP2 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (2899320629842609513367733923424350106424695639699286010356201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2899320629842609513367733923424350106424695639699286010356201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2899320629842609513367733923424350106424695639699286010356201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP2 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 2 q11EdgeS005G033082P07AtanP2 q11EdgeS005G033082P07AtanP3 q11EdgeS005G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6045d02764c709c : q11EdgeS005G033082P07AtanP4 = N3.frac (413423342894120692906409727090352874794125616462209735957132413219142859501461601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP4_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP4 = N3.frac (413423342894120692906409727090352874794125616462209735957132413219142859501461601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6045d02764c709c
  have hBridge2 : q11EdgeS005G033082P07AtanP3 = N3.frac (2899320629842609513367733923424350106424695639699286010356201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5b7d144a5fc5a9c2
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2899320629842609513367733923424350106424695639699286010356201 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (413423342894120692906409727090352874794125616462209735957132413219142859501461601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP3 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (413423342894120692906409727090352874794125616462209735957132413219142859501461601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413423342894120692906409727090352874794125616462209735957132413219142859501461601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (413423342894120692906409727090352874794125616462209735957132413219142859501461601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP3 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 3 q11EdgeS005G033082P07AtanP3 q11EdgeS005G033082P07AtanP4 q11EdgeS005G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63d23ca2d4c86eca : q11EdgeS005G033082P07AtanP5 = N3.frac (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP5_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP5 = N3.frac (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_63d23ca2d4c86eca
  have hBridge2 : q11EdgeS005G033082P07AtanP4 = N3.frac (413423342894120692906409727090352874794125616462209735957132413219142859501461601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6045d02764c709c
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413423342894120692906409727090352874794125616462209735957132413219142859501461601 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP4 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP4 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 4 q11EdgeS005G033082P07AtanP4 q11EdgeS005G033082P07AtanP5 q11EdgeS005G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f281cf78bbf417ec : q11EdgeS005G033082P07AtanP6 = N3.frac (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanP6_exact : (q11EdgeS005G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P07AtanP6 = N3.frac (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f281cf78bbf417ec
  have hBridge2 : q11EdgeS005G033082P07AtanP5 = N3.frac (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_63d23ca2d4c86eca
  have hBridge3 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11941238549 : Int) * (11941238549 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142593178084123625401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P07AtanDown ^ 2) = (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanDown) := pow_two q11EdgeS005G033082P07AtanDown
  have hBridge10 : (q11EdgeS005G033082P07AtanDown ^ 2) = N3.frac (142593178084123625401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58951348357435057546741203931267479391901954302640081507273513268079718096123219766562907334509727001 : Int) * (142593178084123625401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P07AtanP5 * (q11EdgeS005G033082P07AtanDown ^ 2)) = N3.frac (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P07AtanP5 * (q11EdgeS005G033082P07AtanDown ^ 2)) = q11EdgeS005G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P07AtanDown ^ 2) 5 q11EdgeS005G033082P07AtanP5 q11EdgeS005G033082P07AtanP6 q11EdgeS005G033082P07AtanP5_exact hBridge19
def q11EdgeS005G033082P07AtanSeries : QI := ⟨((100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891 : Rat) / (45045 * 2 ^ 494)), ((100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G033082P07AtanShifted : QI := ⟨((63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G033082P07AtanPositive : QI := ⟨((281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G033082P07AtanValue : QI := ⟨((-1410016996761 : Rat) / 1099511627776), ((-1410016996759 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_79f2112c43bb29b2 : q11EdgeS005G033082P07AtanSeries.lo = N3.frac (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a662e0082796e81d : q11EdgeS005G033082P07AtanSeries.hi = N3.frac (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanSeries_exact : atser q11EdgeS005G033082P07AtanRatio = q11EdgeS005G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P07AtanRatio q11EdgeS005G033082P07AtanDown q11EdgeS005G033082P07AtanUp q11EdgeS005G033082P07AtanH0 q11EdgeS005G033082P07AtanP6 q11EdgeS005G033082P07AtanSeries
    q11EdgeS005G033082P07AtanDown_exact q11EdgeS005G033082P07AtanUp_exact q11EdgeS005G033082P07AtanH0_exact q11EdgeS005G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07AtanDown = N3.frac (11941238549) (274877906944) := by simp only [q11EdgeS005G033082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P07AtanUp = N3.frac (47764954197) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P07AtanH0 = N3.frac (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_23961e03a40a0d9a
  have hBridge7 : q11EdgeS005G033082P07AtanP6 = N3.frac (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f281cf78bbf417ec
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (11941238549 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11941238549 : Int) * (8527635198676507700317317134193703217510149042519678715871521981664728374622165470151542059118920408237641448321311293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (101830526166245187531724486895092054893997523545271427573059836418755725660652315622030302908145689354110141215534633750200633857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) = N3.frac (101830526166245187531724486895092054893997523545271427573059836418755725660652315622030302908145689354110141215534633750200633857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11941238549 : Int) * (8406060114630945930307435246352458542346501115922070288976274774166637447683460881830573743727587726894770852222899152401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) = N3.frac (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat)) = N3.frac (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((101830526166245187531724486895092054893997523545271427573059836418755725660652315622030302908145689354110141215534633750200633857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) - ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat))) = N3.frac (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((101830526166245187531724486895092054893997523545271427573059836418755725660652315622030302908145689354110141215534633750200633857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (100378769086042410451321813185065289586792388040720143414611062079694920439984713831848780875387117519175121767085665699190247106149 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (100023261249694986268918447298574686370238902643211418754378018449153062056517899116361322068786352331603818775933000529864536798670800726682853105544461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) + ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat))) = N3.frac (100023261249694986268918447298574686370238902643211418754378018449153062056517899116361322068786352331603818775933000529864536798670800726682853105544461) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((47764954197 : Int) * 274877906944 - (11941238549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P07AtanUp - q11EdgeS005G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((100023261249694986268918447298574686370238902643211418754378018449153062056517899116361322068786352331603818775933000529864536798670800726682853105544461 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) + ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P07AtanUp - q11EdgeS005G033082P07AtanDown)) = N3.frac (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P07AtanSeries.lo = N3.frac (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79f2112c43bb29b2
  have hBridge52 : q11EdgeS005G033082P07AtanSeries.hi = N3.frac (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a662e0082796e81d
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) - ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat))) = q11EdgeS005G033082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanH0) + ((q11EdgeS005G033082P07AtanDown * q11EdgeS005G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P07AtanUp - q11EdgeS005G033082P07AtanDown)) = q11EdgeS005G033082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7e7a75b4371c7110 : q11EdgeS005G033082P07AtanShifted.lo = N3.frac (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95e070bfa4d8d66a : q11EdgeS005G033082P07AtanShifted.hi = N3.frac (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanShifted_exact : atanS q11EdgeS005G033082P07AtanReduced = q11EdgeS005G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P07AtanReduced q11EdgeS005G033082P07AtanRatio q11EdgeS005G033082P07AtanIndex q11EdgeS005G033082P07AtanSeries q11EdgeS005G033082P07AtanShifted
    q11EdgeS005G033082P07AtanIndex_exact q11EdgeS005G033082P07AtanRatio_exact q11EdgeS005G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P07AtanSeries.lo = N3.frac (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79f2112c43bb29b2
  have hBridge9 : q11EdgeS005G033082P07AtanSeries.hi = N3.frac (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a662e0082796e81d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (100023261249694985573293577532300781942578737270708961917906769326962468193263238904075523419692285476891767309500276121980942952767137431294440659931891 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082P07AtanSeries.lo) = N3.frac (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (100023261251790375090415766491201520989523073155208844360276273938777364521931780507277674673984961987885513483816811588152809437711828959025953725033741 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082P07AtanSeries.hi) = N3.frac (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P07AtanShifted.lo = N3.frac (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e7a75b4371c7110
  have hBridge21 : q11EdgeS005G033082P07AtanShifted.hi = N3.frac (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95e070bfa4d8d66a
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082P07AtanSeries.lo) = q11EdgeS005G033082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082P07AtanSeries.hi) = q11EdgeS005G033082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed131d083b9e2e06 : q11EdgeS005G033082P07AtanPositive.lo = N3.frac (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4652e4b8c5f7e334 : q11EdgeS005G033082P07AtanPositive.hi = N3.frac (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P07AtanPositive_exact : atanP q11EdgeS005G033082P07AtanMagnitude = q11EdgeS005G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P07AtanMagnitude q11EdgeS005G033082P07AtanReduced q11EdgeS005G033082P07AtanShifted q11EdgeS005G033082P07AtanPositive
    q11EdgeS005G033082P07AtanReduced_exact q11EdgeS005G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07AtanMagnitude = N3.frac (29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8895201247243750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8895201247243750000000 < (29984105175962600107477 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P07AtanShifted.lo = N3.frac (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e7a75b4371c7110
  have hBridge24 : q11EdgeS005G033082P07AtanShifted.hi = N3.frac (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95e070bfa4d8d66a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (63365046954511975881246868238477381809685330459522946910320434520169920093932702500265467693777670016623584729043020967013698398776686543091255649142863069102476655997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P07AtanShifted.hi) = N3.frac (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (63365046954312143964272800769185976847035499646718261550224269612529443461934675560103407471758670518505074545687959293860174541765022413935325936476683508887935746691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P07AtanShifted.lo) = N3.frac (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P07AtanPositive.lo = N3.frac (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed131d083b9e2e06
  have hBridge46 : q11EdgeS005G033082P07AtanPositive.hi = N3.frac (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4652e4b8c5f7e334
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P07AtanShifted.hi) = q11EdgeS005G033082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P07AtanShifted.lo) = q11EdgeS005G033082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P07AtanValue_exact : atanI q11EdgeS005G033082P07AtanArgument = q11EdgeS005G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P07AtanArgument q11EdgeS005G033082P07AtanMagnitude q11EdgeS005G033082P07AtanPositive q11EdgeS005G033082P07AtanValue
    q11EdgeS005G033082P07AtanMagnitude_exact q11EdgeS005G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07AtanArgument = N3.frac (-29984105175962600107477) (8895201247243750000000) := by simp only [q11EdgeS005G033082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8895201247243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-29984105175962600107477 : Int) * 1 < (0 : Int) * 8895201247243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P07AtanPositive.lo = N3.frac (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed131d083b9e2e06
  have hBridge10 : q11EdgeS005G033082P07AtanPositive.hi = N3.frac (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4652e4b8c5f7e334
  have hBridge11 : (-q11EdgeS005G033082P07AtanPositive.hi) = N3.frac (-281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1410016996761 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148539658764224863213317207513206163290245192668735177672480379006585469937720674237523361281497275309033402799363879854018010586368857317999523602018464082281036251136 rfl
  have hInt14 : (-281766305268555120337007780702610942740171413569376800940977811339915558153736230185619707750835644803969096327659908296174728460064885884116163470931101666979867819389 : Int) * 1099511627776 < ((-1410016996761 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71177784124812433759470366261845674588576062544301737156348879190797139398429860697350370613026155692364103626204497221490511389371050200159602925981535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P07AtanPositive.hi)) = N3.frac (-1410016996761) 1099511627776 := root129_rdn_cert (-1410016996761 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P07AtanPositive.lo) = N3.frac (-281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1410016996759 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148539733396852390189299770207898196777669359319165323115529001240959239264351244721825571902264880886248307392291568055874714598869416398603716715082354496822398943231 rfl
  have hInt19 : (-281766305268355288418935126018874351292657644887696856391487540156209896947594056954470734482135892631176217484832229468014217070925379869582691148386222569174531277443 : Int) * 1099511627776 ≤ (-1410016996759 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71177709492184906783487803567153641101151895893871591713300256956423370071799290213048159992258550115149199033276809019633807376870491119555409812917645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P07AtanPositive.lo)) = N3.frac (-1410016996759) 1099511627776 := root129_rup_cert (-1410016996759 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P07AtanValue.lo = N3.frac (-1410016996761) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P07AtanValue.hi = N3.frac (-1410016996759) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1410016996761 : Int) * 1099511627776 = (-1410016996761 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P07AtanPositive.hi)) = q11EdgeS005G033082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1410016996759 : Int) * 1099511627776 = (-1410016996759 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P07AtanPositive.lo)) = q11EdgeS005G033082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P07 : EV := ⟨⟨((514091779571 : Rat) / 1099511627776), ((514091779575 : Rat) / 1099511627776)⟩, ⟨((513161110313 : Rat) / 2199023255552), ((513161110317 : Rat) / 2199023255552)⟩, ⟨((-1410016996761 : Rat) / 1099511627776), ((-1410016996759 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P07AtU_exact : edge q11EdgeS005G033082P07U q11EdgeS005G033082Y = q11EdgeS005G033082P07 := by
  refine q11Edge082_exact q11EdgeS005G033082P07U q11EdgeS005G033082Y q11EdgeS005G033082P07LogArgument q11EdgeS005G033082P07AtanArgument q11EdgeS005G033082P07LogValue q11EdgeS005G033082P07AtanValue q11EdgeS005G033082P07
    q11EdgeS005G033082P07LogArgument_exact q11EdgeS005G033082P07AtanArgument_exact q11EdgeS005G033082P07LogValue_exact q11EdgeS005G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P07U = N3.frac (-29984105175962600107477) (24766295621049717775625) := by simp only [q11EdgeS005G033082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (24766295621049717775625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-29984105175962600107477 : Int) * 1 < (0 : Int) * 24766295621049717775625 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P07LogValue.lo = N3.frac (513161110313) (1099511627776) := by simp only [q11EdgeS005G033082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P07LogValue.hi = N3.frac (513161110317) (1099511627776) := by simp only [q11EdgeS005G033082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (513161110313 : Int) * (2199023255552 : Int) = (513161110313 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) = N3.frac (513161110313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (513161110317 : Int) * (2199023255552 : Int) = (513161110317 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) = N3.frac (513161110317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P07AtanValue.lo = N3.frac (-1410016996761) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P07AtanValue.hi = N3.frac (-1410016996759) (1099511627776) := by simp only [q11EdgeS005G033082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((513161110317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1685862145235 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1685862145235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10892332004912798416521138274304000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-29984105175962600107477 : Int) * (-1685862145235 : Int) * (10892332004912798416521138274304000 : Int) = (10109813574980035234663923356684419 : Int) * 24766295621049717775625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (10109813574980035234663923356684419) (10892332004912798416521138274304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-1410016996761 : Int) * (340385375153524950516285571072 : Int) = (-156779811852791672549093671875 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.lo) = N3.frac (-156779811852791672549093671875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10892332004912798416521138274304000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10892332004912798416521138274304000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10109813574980035234663923356684419 : Int) * 340385375153524950516285571072 + (-156779811852791672549093671875 : Int) * 10892332004912798416521138274304000) * (10892332004912798416521138274304000 : Int) = (5092859595690701713092925856684419 : Int) * 10892332004912798416521138274304000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.lo)) = N3.frac (5092859595690701713092925856684419) (10892332004912798416521138274304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((513161110313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1685862145239 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1685862145239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (24766295621049717775625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-29984105175962600107477 : Int) * (-1685862145239 : Int) * (54461660024563992082605691371520000 : Int) = (50549067875020112594023467183852003 : Int) * 24766295621049717775625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (50549067875020112594023467183852003) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-1410016996759 : Int) * (340385375153524950516285571072 : Int) = (-156779811852569292517912578125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.hi) = N3.frac (-156779811852569292517912578125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((50549067875020112594023467183852003 : Int) * 340385375153524950516285571072 + (-156779811852569292517912578125 : Int) * 54461660024563992082605691371520000) * (54461660024563992082605691371520000 : Int) = (25464297978609025791157454683852003 : Int) * 54461660024563992082605691371520000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.hi)) = N3.frac (25464297978609025791157454683852003) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10892332004912798416521138274304000 : Nat) := by decide +kernel
  have hInt79 : (514091779571 : Int) * 10892332004912798416521138274304000 ≤ (5092859595690701713092925856684419 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5092859595690701713092925856684419 : Int) * 1099511627776 < ((514091779571 : Int)+1) * 10892332004912798416521138274304000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.lo))) = N3.frac (514091779571) 1099511627776 := root129_rdn_cert (514091779571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54461660024563992082605691371520000 : Nat) := by decide +kernel
  have hInt83 : ((514091779575 : Int)-1) * 54461660024563992082605691371520000 < (25464297978609025791157454683852003 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (25464297978609025791157454683852003 : Int) * 1099511627776 ≤ (514091779575 : Int) * 54461660024563992082605691371520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.hi))) = N3.frac (514091779575) 1099511627776 := root129_rup_cert (514091779575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P07.g.lo = N3.frac (514091779571) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (514091779571 : Int) * 1099511627776 = (514091779571 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.lo))) = q11EdgeS005G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P07.g.hi = N3.frac (514091779575) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (514091779575 : Int) * 1099511627776 = (514091779575 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P07AtanValue.hi))) = q11EdgeS005G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P07.l.lo = N3.frac (513161110313) (2199023255552) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (513161110313 : Int) * 2199023255552 = (513161110313 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.lo) = q11EdgeS005G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P07.l.hi = N3.frac (513161110317) (2199023255552) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (513161110317 : Int) * 2199023255552 = (513161110317 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P07LogValue.hi) = q11EdgeS005G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P07.a.lo = N3.frac (-1410016996761) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1410016996761 : Int) * 1099511627776 = (-1410016996761 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P07AtanValue.lo = q11EdgeS005G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P07.a.hi = N3.frac (-1410016996759) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1410016996759 : Int) * 1099511627776 = (-1410016996759 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P07AtanValue.hi = q11EdgeS005G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P07_exact : edge (q11EdgeS005G033082X - pinnedEdge 7) q11EdgeS005G033082Y = q11EdgeS005G033082P07 := by
  rw [q11EdgeS005G033082P07U_exact]
  exact q11EdgeS005G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
