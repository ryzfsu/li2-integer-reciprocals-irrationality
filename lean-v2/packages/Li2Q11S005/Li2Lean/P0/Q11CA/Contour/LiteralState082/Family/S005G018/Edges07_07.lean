/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G018.Coordinates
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

def q11EdgeS005G018082P07U : Rat := ((-1545478022724166021877 : Rat) / 2464988254959352275625)
def q11EdgeS005G018082P07LogArgument : Rat := ((8419178823618609869582729864329159642603129 : Rat) / 6076167097087552698647947806246865969140625)
def q11EdgeS005G018082P07AtanArgument : Rat := ((-1545478022724166021877 : Rat) / 2455743574743750000000)
theorem q11EdgeS005G018082P07U_exact : q11EdgeS005G018082X - pinnedEdge 7 = q11EdgeS005G018082P07U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (36 : Int) * 19719906039674818205000) * (2464988254959352275625 : Int) = (-1545478022724166021877 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 7) = N3.frac (-1545478022724166021877) (2464988254959352275625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P07U = N3.frac (-1545478022724166021877) (2464988254959352275625) := by simp only [q11EdgeS005G018082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1545478022724166021877 : Int) * 2464988254959352275625 = (-1545478022724166021877 : Int) * 2464988254959352275625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 7) = q11EdgeS005G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P07LogArgument_exact : q11EdgeS005G018082P07U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P07LogArgument := by
  have hBridge1 : q11EdgeS005G018082P07U = N3.frac (-1545478022724166021877) (2464988254959352275625) := by simp only [q11EdgeS005G018082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1545478022724166021877 : Int) * (-1545478022724166021877 : Int) * (6076167097087552698647947806246865969140625 : Int) = (2388502318723397826704565801829159642603129 : Int) * 2464988254959352275625 * 2464988254959352275625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07U * q11EdgeS005G018082P07U) = N3.frac (2388502318723397826704565801829159642603129) (6076167097087552698647947806246865969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07U ^ 2) = (q11EdgeS005G018082P07U * q11EdgeS005G018082P07U) := pow_two q11EdgeS005G018082P07U
  have hBridge8 : (q11EdgeS005G018082P07U ^ 2) = N3.frac (2388502318723397826704565801829159642603129) (6076167097087552698647947806246865969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2388502318723397826704565801829159642603129 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 6076167097087552698647947806246865969140625) * (6076167097087552698647947806246865969140625 : Int) = (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P07U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P07LogArgument = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := by simp only [q11EdgeS005G018082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 = (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P07U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P07AtanArgument_exact : q11EdgeS005G018082P07U / q11EdgeS005G018082Y = q11EdgeS005G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P07U = N3.frac (-1545478022724166021877) (2464988254959352275625) := by simp only [q11EdgeS005G018082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1545478022724166021877 : Int) * 3943981207934963641 * (2455743574743750000000 : Int) = (-1545478022724166021877 : Int) * 2464988254959352275625 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07U / q11EdgeS005G018082Y) = N3.frac (-1545478022724166021877) (2455743574743750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P07AtanArgument = N3.frac (-1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1545478022724166021877 : Int) * 2455743574743750000000 = (-1545478022724166021877 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P07U / q11EdgeS005G018082Y) = q11EdgeS005G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P07LogK : Int := 1
def q11EdgeS005G018082P07LogDown : Rat := ((380872714039 : Rat) / 549755813888)
def q11EdgeS005G018082P07LogUp : Rat := ((761745428079 : Rat) / 1099511627776)
def q11EdgeS005G018082P07LogY : Rat := ((-168883099849 : Rat) / 930628527927)
theorem q11EdgeS005G018082P07LogK_exact : logRed q11EdgeS005G018082P07LogArgument = q11EdgeS005G018082P07LogK := by
  have hBridge1 : q11EdgeS005G018082P07LogArgument = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := by simp only [q11EdgeS005G018082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6076167097087552698647947806246865969140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-787016746452674060741044884329580064747656 : Int) * 8419178823618609869582729864329159642603129 + (1090495804294714296640856068019963004319033 : Int) * 6076167097087552698647947806246865969140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P07LogArgument.num = (8419178823618609869582729864329159642603129 : Int) ∧ q11EdgeS005G018082P07LogArgument.den = (6076167097087552698647947806246865969140625 : Nat) := N3.canonical hInt2 (-787016746452674060741044884329580064747656) (1090495804294714296640856068019963004319033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8419178823618609869582729864329159642603129 := by decide +kernel
  have hInt6 : (8419178823618609869582729864329159642603129 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8419178823618609869582729864329159642603129 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6076167097087552698647947806246865969140625 := by decide +kernel
  have hInt9 : (6076167097087552698647947806246865969140625 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6076167097087552698647947806246865969140625 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8419178823618609869582729864329159642603129 : Int) * 1 * (6076167097087552698647947806246865969140625 : Int) = (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P07LogArgument / pow2z (0 : Int)) = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6076167097087552698647947806246865969140625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6076167097087552698647947806246865969140625 < (8419178823618609869582729864329159642603129 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G018082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8419178823618609869582729864329159642603129 : Int) - (Nat.log2 6076167097087552698647947806246865969140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G018082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G018082P07LogDown_exact : rdn (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK) = q11EdgeS005G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogArgument = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := by simp only [q11EdgeS005G018082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12152334194175105397295895612493731938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8419178823618609869582729864329159642603129 : Int) * 1 * (12152334194175105397295895612493731938281250 : Int) = (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK) = N3.frac (8419178823618609869582729864329159642603129) (12152334194175105397295895612493731938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12152334194175105397295895612493731938281250 : Nat) := by decide +kernel
  have hInt17 : (761745428078 : Int) * 12152334194175105397295895612493731938281250 ≤ (8419178823618609869582729864329159642603129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8419178823618609869582729864329159642603129 : Int) * 1099511627776 < ((761745428078 : Int)+1) * 12152334194175105397295895612493731938281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK)) = N3.frac (761745428078) 1099511627776 := root129_rdn_cert (761745428078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P07LogDown = N3.frac (380872714039) (549755813888) := by simp only [q11EdgeS005G018082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761745428078 : Int) * 549755813888 = (380872714039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK)) = q11EdgeS005G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P07LogUp_exact : rup (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK) = q11EdgeS005G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogArgument = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := by simp only [q11EdgeS005G018082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6076167097087552698647947806246865969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12152334194175105397295895612493731938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8419178823618609869582729864329159642603129 : Int) * 1 * (12152334194175105397295895612493731938281250 : Int) = (8419178823618609869582729864329159642603129 : Int) * 6076167097087552698647947806246865969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK) = N3.frac (8419178823618609869582729864329159642603129) (12152334194175105397295895612493731938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12152334194175105397295895612493731938281250 : Nat) := by decide +kernel
  have hInt17 : ((761745428079 : Int)-1) * 12152334194175105397295895612493731938281250 < (8419178823618609869582729864329159642603129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8419178823618609869582729864329159642603129 : Int) * 1099511627776 ≤ (761745428079 : Int) * 12152334194175105397295895612493731938281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK)) = N3.frac (761745428079) 1099511627776 := root129_rup_cert (761745428079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P07LogUp = N3.frac (761745428079) (1099511627776) := by simp only [q11EdgeS005G018082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761745428079 : Int) * 1099511627776 = (761745428079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P07LogArgument / pow2z q11EdgeS005G018082P07LogK)) = q11EdgeS005G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P07LogY_exact : logCoordinate q11EdgeS005G018082P07LogDown = q11EdgeS005G018082P07LogY := by
  have hBridge1 : q11EdgeS005G018082P07LogDown = N3.frac (380872714039) (549755813888) := by simp only [q11EdgeS005G018082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((380872714039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-168883099849 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P07LogDown - (1 : Rat)) = N3.frac (-168883099849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((380872714039 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (930628527927 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P07LogDown + (1 : Rat)) = N3.frac (930628527927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-168883099849 : Int) * 549755813888 * (930628527927 : Int) = (-168883099849 : Int) * 549755813888 * (930628527927 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P07LogDown - (1 : Rat)) / (q11EdgeS005G018082P07LogDown + (1 : Rat))) = N3.frac (-168883099849) (930628527927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P07LogDown = ((q11EdgeS005G018082P07LogDown - (1 : Rat)) / (q11EdgeS005G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P07LogDown = N3.frac (-168883099849) (930628527927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-168883099849 : Int) * 930628527927 = (-168883099849 : Int) * 930628527927 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P07LogDown = q11EdgeS005G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P07LogH0 : Rat := ((9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228 : Rat) / 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565)
def q11EdgeS005G018082P07LogH1 : Rat := ((3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263 : Rat) / 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485)
def q11EdgeS005G018082P07LogH2 : Rat := ((2439437211859619657599830270125128218255014613441569595985385097603206368 : Rat) / 11909666589269515024498639755309862217803104361984482200215059508166041965)
def q11EdgeS005G018082P07LogH3 : Rat := ((403231885795927975697602961415779387259667033595 : Rat) / 2750279782556832575195896530538814335456233812217)
def q11EdgeS005G018082P07LogH4 : Rat := ((362350279245881146018364 : Rat) / 3175588008969108402696873)
def q11EdgeS005G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P07LogP1 : Rat := ((28521501414607303822801 : Rat) / 866069456991575018917329)
def q11EdgeS005G018082P07LogP2 : Rat := ((813476042943446433077861471814416708407485601 : Rat) / 750076304333681611417062690146949364215336494241)
def q11EdgeS005G018082P07LogP3 : Rat := ((23201558109560659273700067799509160382744133837746013136331662988401 : Rat) / 649618177596519001336289441198719757334714783380971756375366882263602289)
def q11EdgeS005G018082P07LogP4 : Rat := ((661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201 : Rat) / 562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081)
def q11EdgeS005G018082P07LogP5 : Rat := ((18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001 : Rat) / 487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649)
def q11EdgeS005G018082P07LogP6 : Rat := ((538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801 : Rat) / 422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521)
theorem q11EdgeS005G018082P07LogH6_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 6 0 = q11EdgeS005G018082P07LogH6 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P07LogH5_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 5 1 = q11EdgeS005G018082P07LogH5 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 866069456991575018917329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH6)) = q11EdgeS005G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 5 0 q11EdgeS005G018082P07LogH6 q11EdgeS005G018082P07LogH5 q11EdgeS005G018082P07LogH6_exact hBridge32
theorem q11EdgeS005G018082P07LogH4_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 4 2 = q11EdgeS005G018082P07LogH4 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH4 = N3.frac (362350279245881146018364) (3175588008969108402696873) := by simp only [q11EdgeS005G018082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9526764026907325208090619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (1 : Int) * (9526764026907325208090619 : Int) = (28521501414607303822801 : Int) * 866069456991575018917329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH5) = N3.frac (28521501414607303822801) (9526764026907325208090619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9526764026907325208090619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3175588008969108402696873 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9526764026907325208090619 + (28521501414607303822801 : Int) * 9) * (3175588008969108402696873 : Int) = (362350279245881146018364 : Int) * 9 * 9526764026907325208090619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH5)) = N3.frac (362350279245881146018364) (3175588008969108402696873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3175588008969108402696873 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3175588008969108402696873 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (362350279245881146018364 : Int) * 3175588008969108402696873 = (362350279245881146018364 : Int) * 3175588008969108402696873 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH5)) = q11EdgeS005G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 4 1 q11EdgeS005G018082P07LogH5 q11EdgeS005G018082P07LogH4 q11EdgeS005G018082P07LogH5_exact hBridge32
theorem q11EdgeS005G018082P07LogH3_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 3 3 = q11EdgeS005G018082P07LogH3 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH3 = N3.frac (403231885795927975697602961415779387259667033595) (2750279782556832575195896530538814335456233812217) := by simp only [q11EdgeS005G018082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH4 = N3.frac (362350279245881146018364) (3175588008969108402696873) := by simp only [q11EdgeS005G018082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3175588008969108402696873 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (362350279245881146018364 : Int) * (2750279782556832575195896530538814335456233812217 : Int) = (10334774002094750669617742767377339337347917564 : Int) * 866069456991575018917329 * 3175588008969108402696873 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH4) = N3.frac (10334774002094750669617742767377339337347917564) (2750279782556832575195896530538814335456233812217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2750279782556832575195896530538814335456233812217 + (10334774002094750669617742767377339337347917564 : Int) * 7) * (2750279782556832575195896530538814335456233812217 : Int) = (403231885795927975697602961415779387259667033595 : Int) * 7 * 2750279782556832575195896530538814335456233812217 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH4)) = N3.frac (403231885795927975697602961415779387259667033595) (2750279782556832575195896530538814335456233812217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (403231885795927975697602961415779387259667033595 : Int) * 2750279782556832575195896530538814335456233812217 = (403231885795927975697602961415779387259667033595 : Int) * 2750279782556832575195896530538814335456233812217 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH4)) = q11EdgeS005G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 3 2 q11EdgeS005G018082P07LogH4 q11EdgeS005G018082P07LogH3 q11EdgeS005G018082P07LogH4_exact hBridge32
theorem q11EdgeS005G018082P07LogH2_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 2 4 = q11EdgeS005G018082P07LogH2 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH2 = N3.frac (2439437211859619657599830270125128218255014613441569595985385097603206368) (11909666589269515024498639755309862217803104361984482200215059508166041965) := by simp only [q11EdgeS005G018082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH3 = N3.frac (403231885795927975697602961415779387259667033595) (2750279782556832575195896530538814335456233812217) := by simp only [q11EdgeS005G018082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2750279782556832575195896530538814335456233812217 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2381933317853903004899727951061972443560620872396896440043011901633208393 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (403231885795927975697602961415779387259667033595 : Int) * (2381933317853903004899727951061972443560620872396896440043011901633208393 : Int) = (11500778801143330540020463812631154938878748208934631188474639193999595 : Int) * 866069456991575018917329 * 2750279782556832575195896530538814335456233812217 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH3) = N3.frac (11500778801143330540020463812631154938878748208934631188474639193999595) (2381933317853903004899727951061972443560620872396896440043011901633208393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2381933317853903004899727951061972443560620872396896440043011901633208393 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11909666589269515024498639755309862217803104361984482200215059508166041965 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2381933317853903004899727951061972443560620872396896440043011901633208393 + (11500778801143330540020463812631154938878748208934631188474639193999595 : Int) * 5) * (11909666589269515024498639755309862217803104361984482200215059508166041965 : Int) = (2439437211859619657599830270125128218255014613441569595985385097603206368 : Int) * 5 * 2381933317853903004899727951061972443560620872396896440043011901633208393 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH3)) = N3.frac (2439437211859619657599830270125128218255014613441569595985385097603206368) (11909666589269515024498639755309862217803104361984482200215059508166041965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11909666589269515024498639755309862217803104361984482200215059508166041965 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11909666589269515024498639755309862217803104361984482200215059508166041965 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2439437211859619657599830270125128218255014613441569595985385097603206368 : Int) * 11909666589269515024498639755309862217803104361984482200215059508166041965 = (2439437211859619657599830270125128218255014613441569595985385097603206368 : Int) * 11909666589269515024498639755309862217803104361984482200215059508166041965 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH3)) = q11EdgeS005G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 2 3 q11EdgeS005G018082P07LogH3 q11EdgeS005G018082P07LogH2 q11EdgeS005G018082P07LogH3_exact hBridge32
theorem q11EdgeS005G018082P07LogH1_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 1 5 = q11EdgeS005G018082P07LogH1 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH1 = N3.frac (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263) (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485) := by simp only [q11EdgeS005G018082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH2 = N3.frac (2439437211859619657599830270125128218255014613441569595985385097603206368) (11909666589269515024498639755309862217803104361984482200215059508166041965) := by simp only [q11EdgeS005G018082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11909666589269515024498639755309862217803104361984482200215059508166041965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (2439437211859619657599830270125128218255014613441569595985385097603206368 : Int) * (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) = (69576411888899839177981114847760110049227446741420938886507754279311995908146368081921306796768 : Int) * 866069456991575018917329 * 11909666589269515024498639755309862217803104361984482200215059508166041965 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH2) = N3.frac (69576411888899839177981114847760110049227446741420938886507754279311995908146368081921306796768) (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 + (69576411888899839177981114847760110049227446741420938886507754279311995908146368081921306796768 : Int) * 3) * (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) = (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263 : Int) * 3 * 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH2)) = N3.frac (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263) (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263 : Int) * 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 = (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263 : Int) * 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH2)) = q11EdgeS005G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 1 4 q11EdgeS005G018082P07LogH2 q11EdgeS005G018082P07LogH1 q11EdgeS005G018082P07LogH2_exact hBridge32
theorem q11EdgeS005G018082P07LogH0_exact : hsum (q11EdgeS005G018082P07LogY ^ 2) 0 6 = q11EdgeS005G018082P07LogH0 := by
  have hBridge1 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge8 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P07LogH0 = N3.frac (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228) (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565) := by simp only [q11EdgeS005G018082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P07LogH1 = N3.frac (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263) (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485) := by simp only [q11EdgeS005G018082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28521501414607303822801 : Int) * (3507775903862017235246435820033663305603525127471221374275736102918905939315684892081947133367263 : Int) * (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) = (100047035404125938351918226006138886889187399032556109805087164048002620613486206393336651725108525865663404203406363663 : Int) * 866069456991575018917329 * 10314598475919352188205364115557709586662893042189401306167685045918781830222615572000077479711485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH1) = N3.frac (100047035404125938351918226006138886889187399032556109805087164048002620613486206393336651725108525865663404203406363663) (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 + (100047035404125938351918226006138886889187399032556109805087164048002620613486206393336651725108525865663404203406363663 : Int) * 1) * (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) = (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228 : Int) * 1 * 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH1)) = N3.frac (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228) (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228 : Int) * 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 = (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228 : Int) * 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P07LogY ^ 2) * q11EdgeS005G018082P07LogH1)) = q11EdgeS005G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 0 5 q11EdgeS005G018082P07LogH1 q11EdgeS005G018082P07LogH0 q11EdgeS005G018082P07LogH1_exact hBridge32
theorem q11EdgeS005G018082P07LogP0_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P07LogP0 := by
  have hBridge1 : q11EdgeS005G018082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P07LogP1_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P07LogP1 := by
  have hBridge1 : q11EdgeS005G018082P07LogP1 = N3.frac (28521501414607303822801) (866069456991575018917329) := by simp only [q11EdgeS005G018082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28521501414607303822801 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 1 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP0 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28521501414607303822801 : Int) * 866069456991575018917329 = (28521501414607303822801 : Int) * 866069456991575018917329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP0 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 0 q11EdgeS005G018082P07LogP0 q11EdgeS005G018082P07LogP1 q11EdgeS005G018082P07LogP0_exact hBridge19
theorem q11EdgeS005G018082P07LogP2_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P07LogP2 := by
  have hBridge1 : q11EdgeS005G018082P07LogP2 = N3.frac (813476042943446433077861471814416708407485601) (750076304333681611417062690146949364215336494241) := by simp only [q11EdgeS005G018082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP1 = N3.frac (28521501414607303822801) (866069456991575018917329) := by simp only [q11EdgeS005G018082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (750076304333681611417062690146949364215336494241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28521501414607303822801 : Int) * (28521501414607303822801 : Int) * (750076304333681611417062690146949364215336494241 : Int) = (813476042943446433077861471814416708407485601 : Int) * 866069456991575018917329 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP1 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (813476042943446433077861471814416708407485601) (750076304333681611417062690146949364215336494241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (750076304333681611417062690146949364215336494241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (750076304333681611417062690146949364215336494241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (813476042943446433077861471814416708407485601 : Int) * 750076304333681611417062690146949364215336494241 = (813476042943446433077861471814416708407485601 : Int) * 750076304333681611417062690146949364215336494241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP1 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 1 q11EdgeS005G018082P07LogP1 q11EdgeS005G018082P07LogP2 q11EdgeS005G018082P07LogP1_exact hBridge19
theorem q11EdgeS005G018082P07LogP3_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P07LogP3 := by
  have hBridge1 : q11EdgeS005G018082P07LogP3 = N3.frac (23201558109560659273700067799509160382744133837746013136331662988401) (649618177596519001336289441198719757334714783380971756375366882263602289) := by simp only [q11EdgeS005G018082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP2 = N3.frac (813476042943446433077861471814416708407485601) (750076304333681611417062690146949364215336494241) := by simp only [q11EdgeS005G018082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (750076304333681611417062690146949364215336494241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (649618177596519001336289441198719757334714783380971756375366882263602289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (813476042943446433077861471814416708407485601 : Int) * (28521501414607303822801 : Int) * (649618177596519001336289441198719757334714783380971756375366882263602289 : Int) = (23201558109560659273700067799509160382744133837746013136331662988401 : Int) * 750076304333681611417062690146949364215336494241 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP2 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (23201558109560659273700067799509160382744133837746013136331662988401) (649618177596519001336289441198719757334714783380971756375366882263602289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649618177596519001336289441198719757334714783380971756375366882263602289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (649618177596519001336289441198719757334714783380971756375366882263602289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23201558109560659273700067799509160382744133837746013136331662988401 : Int) * 649618177596519001336289441198719757334714783380971756375366882263602289 = (23201558109560659273700067799509160382744133837746013136331662988401 : Int) * 649618177596519001336289441198719757334714783380971756375366882263602289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP2 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 2 q11EdgeS005G018082P07LogP2 q11EdgeS005G018082P07LogP3 q11EdgeS005G018082P07LogP2_exact hBridge19
theorem q11EdgeS005G018082P07LogP4_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P07LogP4 := by
  have hBridge1 : q11EdgeS005G018082P07LogP4 = N3.frac (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201) (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081) := by simp only [q11EdgeS005G018082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP3 = N3.frac (23201558109560659273700067799509160382744133837746013136331662988401) (649618177596519001336289441198719757334714783380971756375366882263602289) := by simp only [q11EdgeS005G018082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (649618177596519001336289441198719757334714783380971756375366882263602289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23201558109560659273700067799509160382744133837746013136331662988401 : Int) * (28521501414607303822801 : Int) * (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 : Int) = (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201 : Int) * 649618177596519001336289441198719757334714783380971756375366882263602289 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP3 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201) (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201 : Int) * 562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 = (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201 : Int) * 562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP3 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 3 q11EdgeS005G018082P07LogP3 q11EdgeS005G018082P07LogP4 q11EdgeS005G018082P07LogP3_exact hBridge19
theorem q11EdgeS005G018082P07LogP5_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P07LogP5 := by
  have hBridge1 : q11EdgeS005G018082P07LogP5 = N3.frac (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001) (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649) := by simp only [q11EdgeS005G018082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP4 = N3.frac (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201) (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081) := by simp only [q11EdgeS005G018082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (661743272442927905328484427919112269696924391585336493035066833543641569613687531022331201 : Int) * (28521501414607303822801 : Int) * (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 : Int) = (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001 : Int) * 562614462322873755720292588121329613817975984119421889427328275231933554375779031200004226166081 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP4 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001) (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001 : Int) * 487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 = (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001 : Int) * 487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP4 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 4 q11EdgeS005G018082P07LogP4 q11EdgeS005G018082P07LogP5 q11EdgeS005G018082P07LogP4_exact hBridge19
theorem q11EdgeS005G018082P07LogP6_exact : (q11EdgeS005G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P07LogP6 := by
  have hBridge1 : q11EdgeS005G018082P07LogP6 = N3.frac (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801) (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521) := by simp only [q11EdgeS005G018082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P07LogP5 = N3.frac (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001) (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649) := by simp only [q11EdgeS005G018082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge10 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge9.trans hBridge8
  have hInt11 : (487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18873911681087834705193860500375169688496454801049510380447495773535602657403548212500516613261987232066037514001 : Int) * (28521501414607303822801 : Int) * (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 : Int) = (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801 : Int) * 487263201879578216094317118203328186128838821161616113301631916558321173877872452872796134481504492394312515349162917649 * 866069456991575018917329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P07LogP5 * (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801) (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801 : Int) * 422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 = (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801 : Int) * 422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P07LogP5 * (q11EdgeS005G018082P07LogY ^ 2)) = q11EdgeS005G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07LogY ^ 2) 5 q11EdgeS005G018082P07LogP5 q11EdgeS005G018082P07LogP6 q11EdgeS005G018082P07LogP5_exact hBridge19
def q11EdgeS005G018082P07LogPositive : QI := ⟨((358592754869 : Rat) / 1099511627776), ((89648188981 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082P07LogPositive_exact : logPos q11EdgeS005G018082P07LogArgument q11EdgeS005G018082P07LogK = q11EdgeS005G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P07LogArgument q11EdgeS005G018082P07LogK q11EdgeS005G018082P07LogDown q11EdgeS005G018082P07LogUp q11EdgeS005G018082P07LogY q11EdgeS005G018082P07LogH0 q11EdgeS005G018082P07LogP6 q11EdgeS005G018082P07LogPositive
    q11EdgeS005G018082P07LogDown_exact q11EdgeS005G018082P07LogUp_exact q11EdgeS005G018082P07LogY_exact q11EdgeS005G018082P07LogH0_exact q11EdgeS005G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07LogDown = N3.frac (380872714039) (549755813888) := by simp only [q11EdgeS005G018082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P07LogUp = N3.frac (761745428079) (1099511627776) := by simp only [q11EdgeS005G018082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P07LogY = N3.frac (-168883099849) (930628527927) := by simp only [q11EdgeS005G018082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P07LogH0 = N3.frac (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228) (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565) := by simp only [q11EdgeS005G018082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P07LogP6 = N3.frac (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801) (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521) := by simp only [q11EdgeS005G018082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (380872714039 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (930628527927 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-168883099849 : Int) * 1 < (0 : Int) * 930628527927 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082P07LogY) = N3.frac (168883099849) (930628527927) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-168883099849) (930628527927))
  have hInt18 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-168883099849 : Int) * (9033205736529726566747732059733822299251232453662184853668338967617224141707814509061265783886024219761392852271393187228 : Int) * (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) = (-1525555786358909398528725196638325543726868648408140030357565543798077242336254163117364664638350683541595628025464602084964675528572 : Int) * 930628527927 * 8933158701125600628395813833727683412362045054629628743863251803569221521094328302667929132160915693895729448067986823565 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0) = N3.frac (-1525555786358909398528725196638325543726868648408140030357565543798077242336254163117364664638350683541595628025464602084964675528572) (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1525555786358909398528725196638325543726868648408140030357565543798077242336254163117364664638350683541595628025464602084964675528572 : Int) * (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) = (-3051111572717818797057450393276651087453737296816280060715131087596154484672508326234729329276701367083191256050929204169929351057144 : Int) * 1 * 8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) = N3.frac (-3051111572717818797057450393276651087453737296816280060715131087596154484672508326234729329276701367083191256050929204169929351057144) (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392728753456287609954573500765214260060592587617150235192707637436012916783033905643351905939524319152877355645271074130924846912875807565898714536134202967 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168883099849 : Int) * (538312298711319993317518055796288980132614530388643656354554206218569811040812919972967206215275334026242849637528323608947081860536801 : Int) * (392728753456287609954573500765214260060592587617150235192707637436012916783033905643351905939524319152877355645271074130924846912875807565898714536134202967 : Int) = (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 930628527927 * 422003776663822501743716740426966131121827285300073701393788583319422466023254926119188896760561275869675820623196508152196030689471962766039521 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) = N3.frac (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049) (392728753456287609954573500765214260060592587617150235192707637436012916783033905643351905939524319152877355645271074130924846912875807565898714536134202967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (930628527927 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-168883099849 : Int) * (-168883099849 : Int) * (866069456991575018917329 : Int) = (28521501414607303822801 : Int) * 930628527927 * 930628527927 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) = N3.frac (28521501414607303822801) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082P07LogY ^ 2) = (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogY) := pow_two q11EdgeS005G018082P07LogY
  have hBridge39 : (q11EdgeS005G018082P07LogY ^ 2) = N3.frac (28521501414607303822801) (866069456991575018917329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 866069456991575018917329 - (28521501414607303822801 : Int) * 1) * (866069456991575018917329 : Int) = (837547955576967715094528 : Int) * 1 * 866069456991575018917329 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2)) = N3.frac (837547955576967715094528) (866069456991575018917329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (392728753456287609954573500765214260060592587617150235192707637436012916783033905643351905939524319152877355645271074130924846912875807565898714536134202967 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (866069456991575018917329 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (379795363868609962882880356243984767203895576009028166034501831037421101731809610704676084006403952042626344315130017594024784531287469082295131198082514944 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (837547955576967715094528 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 866069456991575018917329 * (379795363868609962882880356243984767203895576009028166034501831037421101731809610704676084006403952042626344315130017594024784531287469082295131198082514944 : Int) = (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 392728753456287609954573500765214260060592587617150235192707637436012916783033905643351905939524319152877355645271074130924846912875807565898714536134202967 * (837547955576967715094528 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))) = N3.frac (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049) (379795363868609962882880356243984767203895576009028166034501831037421101731809610704676084006403952042626344315130017594024784531287469082295131198082514944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (379795363868609962882880356243984767203895576009028166034501831037421101731809610704676084006403952042626344315130017594024784531287469082295131198082514944 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * (189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 : Int) = (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 1 * 379795363868609962882880356243984767203895576009028166034501831037421101731809610704676084006403952042626344315130017594024784531287469082295131198082514944 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2)))) = N3.frac (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049) (189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((761745428079 : Int) * 549755813888 - (380872714039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (761745428078 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (380872714039 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (761745428078 : Int) = (1 : Int) * 1099511627776 * (380872714039 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) / q11EdgeS005G018082P07LogDown) = N3.frac (1) (761745428078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3051111572717818797057450393276651087453737296816280060715131087596154484672508326234729329276701367083191256050929204169929351057144 : Int) * 189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 - (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755) * (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) = (-3833178394950705430344720245598223881677273239364419373700585287445471412933105717301785918507020780190343423276799257203573788470441008873314163785246929743 : Int) * 8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 * 189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) = N3.frac (-3833178394950705430344720245598223881677273239364419373700585287445471412933105717301785918507020780190343423276799257203573788470441008873314163785246929743) (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3833178394950705430344720245598223881677273239364419373700585287445471412933105717301785918507020780190343423276799257203573788470441008873314163785246929743 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) * (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Int) = (324850936943921693558234445774396611376837746052246403984661050645521738957963963191257694877505188026443583941086803289191106452576617613751569485582724136926698289292257 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogK : Rat) * L2.lo)) = N3.frac (324850936943921693558234445774396611376837746052246403984661050645521738957963963191257694877505188026443583941086803289191106452576617613751569485582724136926698289292257) (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3051111572717818797057450393276651087453737296816280060715131087596154484672508326234729329276701367083191256050929204169929351057144 : Int) * 189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 + (90911849693208568458032414577905025035394716997053551391806621354693662115982670977923867068056917625380798361656989333615394055610213256022043049 : Int) * 8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755) * (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) = (-3833178384950401964091777715214658278107720485471000504024694634346743063916802884543692110935395402704082484484911437421304961772747662756190705622822194353 : Int) * 8313452331766789070737702383571136357034386103157221694099984160946952388621382526420707394976471604694534436087374771828728624199755 * 189897681934304981441440178121992383601947788004514083017250915518710550865904805352338042003201976021313172157565008797012392265643734541147565599041257472 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) = N3.frac (-3833178384950401964091777715214658278107720485471000504024694634346743063916802884543692110935395402704082484484911437421304961772747662756190705622822194353) (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (761745428078 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3833178384950401964091777715214658278107720485471000504024694634346743063916802884543692110935395402704082484484911437421304961772747662756190705622822194353 : Int) * 761745428078 + (1 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) * (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) = (-3833178384936690857833169087646882791772378682587281105166263728930148703036654982758092909472118809731816513195963341879695588264843719759379049214676602033 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 * 761745428078 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) / q11EdgeS005G018082P07LogDown)) = N3.frac (-3833178384936690857833169087646882791772378682587281105166263728930148703036654982758092909472118809731816513195963341879695588264843719759379049214676602033) (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3833178384936690857833169087646882791772378682587281105166263728930148703036654982758092909472118809731816513195963341879695588264843719759379049214676602033 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960) * (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Int) = (324850937898932543751448436029535758552070992528786764400351347472415639301134084851225316617133668437296540940962064977905174357455554819807286586220229964807854839503903 : Int) * 10444372506386773979279209796709581098107128340248274565948800353529080297624764294378592310176108681172224468666075483835681574610405399763116107947269160960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) / q11EdgeS005G018082P07LogDown)) + ((q11EdgeS005G018082P07LogK : Rat) * L2.hi)) = N3.frac (324850937898932543751448436029535758552070992528786764400351347472415639301134084851225316617133668437296540940962064977905174357455554819807286586220229964807854839503903) (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (358592754869 : Int) * 996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 ≤ (324850936943921693558234445774396611376837746052246403984661050645521738957963963191257694877505188026443583941086803289191106452576617613751569485582724136926698289292257 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (324850936943921693558234445774396611376837746052246403984661050645521738957963963191257694877505188026443583941086803289191106452576617613751569485582724136926698289292257 : Int) * 1099511627776 < ((358592754869 : Int)+1) * 996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogK : Rat) * L2.lo))) = N3.frac (358592754869) 1099511627776 := root129_rdn_cert (358592754869 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((358592755924 : Int)-1) * 996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 < (324850937898932543751448436029535758552070992528786764400351347472415639301134084851225316617133668437296540940962064977905174357455554819807286586220229964807854839503903 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (324850937898932543751448436029535758552070992528786764400351347472415639301134084851225316617133668437296540940962064977905174357455554819807286586220229964807854839503903 : Int) * 1099511627776 ≤ (358592755924 : Int) * 996052981032063863685532550497968778429711183571650940508728061058910398256756238401278716104136341206762740007979915984695584736862697578727350992896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) / q11EdgeS005G018082P07LogDown)) + ((q11EdgeS005G018082P07LogK : Rat) * L2.hi))) = N3.frac (358592755924) 1099511627776 := root129_rup_cert (358592755924 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082P07LogPositive.lo = N3.frac (358592754869) (1099511627776) := by simp only [q11EdgeS005G018082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082P07LogPositive.hi = N3.frac (89648188981) (274877906944) := by simp only [q11EdgeS005G018082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (358592754869 : Int) * 1099511627776 = (358592754869 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogK : Rat) * L2.lo))) = q11EdgeS005G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (358592755924 : Int) * 274877906944 = (89648188981 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082P07LogY * q11EdgeS005G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082P07LogY) * q11EdgeS005G018082P07LogP6) / ((1 : Rat) - (q11EdgeS005G018082P07LogY ^ 2))))) + ((q11EdgeS005G018082P07LogUp - q11EdgeS005G018082P07LogDown) / q11EdgeS005G018082P07LogDown)) + ((q11EdgeS005G018082P07LogK : Rat) * L2.hi))) = q11EdgeS005G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082P07LogValue : QI := ⟨((358592754869 : Rat) / 1099511627776), ((89648188981 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082P07LogValue_exact : logI q11EdgeS005G018082P07LogArgument = q11EdgeS005G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P07LogArgument q11EdgeS005G018082P07LogK q11EdgeS005G018082P07LogPositive q11EdgeS005G018082P07LogValue q11EdgeS005G018082P07LogK_exact q11EdgeS005G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07LogArgument = N3.frac (8419178823618609869582729864329159642603129) (6076167097087552698647947806246865969140625) := by simp only [q11EdgeS005G018082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6076167097087552698647947806246865969140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6076167097087552698647947806246865969140625 < (8419178823618609869582729864329159642603129 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P07LogPositive.lo = N3.frac (358592754869) (1099511627776) := by simp only [q11EdgeS005G018082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P07LogPositive.hi = N3.frac (89648188981) (274877906944) := by simp only [q11EdgeS005G018082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P07LogValue.lo = N3.frac (358592754869) (1099511627776) := by simp only [q11EdgeS005G018082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P07LogValue.hi = N3.frac (89648188981) (274877906944) := by simp only [q11EdgeS005G018082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (358592754869 : Int) * 1099511627776 = (358592754869 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P07LogPositive.lo = q11EdgeS005G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (89648188981 : Int) * 274877906944 = (89648188981 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P07LogPositive.hi = q11EdgeS005G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P07AtanMagnitude : Rat := ((1545478022724166021877 : Rat) / 2455743574743750000000)
def q11EdgeS005G018082P07AtanReduced : Rat := ((1545478022724166021877 : Rat) / 2455743574743750000000)
def q11EdgeS005G018082P07AtanRatio : Rat := ((-1185318633334585912492 : Rat) / 14459408367147498065631)
def q11EdgeS005G018082P07AtanDown : Rat := ((-90133122109 : Rat) / 1099511627776)
def q11EdgeS005G018082P07AtanUp : Rat := ((-22533280527 : Rat) / 274877906944)
def q11EdgeS005G018082P07AtanIndex : Nat := 3
theorem q11EdgeS005G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P07AtanArgument = q11EdgeS005G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P07AtanArgument = N3.frac (-1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1545478022724166021877 : Int) * 1 < (0 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P07AtanArgument) = N3.frac (1545478022724166021877) (2455743574743750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1545478022724166021877) (2455743574743750000000))
  have hBridge8 : q11EdgeS005G018082P07AtanMagnitude = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1545478022724166021877 : Int) * 2455743574743750000000 = (1545478022724166021877 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P07AtanArgument) = q11EdgeS005G018082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P07AtanMagnitude = q11EdgeS005G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P07AtanMagnitude = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1545478022724166021877 : Int) * 1 ≤ (1 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P07AtanReduced = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1545478022724166021877 : Int) * 2455743574743750000000 = (1545478022724166021877 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P07AtanMagnitude = q11EdgeS005G018082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P07AtanIndex_exact : atIdx q11EdgeS005G018082P07AtanReduced = q11EdgeS005G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P07AtanReduced = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2455743574743750000000 ≤ (1545478022724166021877 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2455743574743750000000 ≤ (1545478022724166021877 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2455743574743750000000 ≤ (1545478022724166021877 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G018082P07AtanIndex]
theorem q11EdgeS005G018082P07AtanRatio_exact : (q11EdgeS005G018082P07AtanReduced - (q11EdgeS005G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P07AtanReduced * ((q11EdgeS005G018082P07AtanIndex : Rat) / 4)) = q11EdgeS005G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P07AtanReduced = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G018082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G018082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1545478022724166021877 : Int) * 4 - (3 : Int) * 2455743574743750000000) * (2455743574743750000000 : Int) = (-296329658333646478123 : Int) * 2455743574743750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P07AtanReduced - ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-296329658333646478123) (2455743574743750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3274324766325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1545478022724166021877 : Int) * (3 : Int) * (3274324766325000000000 : Int) = (1545478022724166021877 : Int) * 2455743574743750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P07AtanReduced * ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1545478022724166021877) (3274324766325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3274324766325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3274324766325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3274324766325000000000 + (1545478022724166021877 : Int) * 1) * (3274324766325000000000 : Int) = (4819802789049166021877 : Int) * 1 * 3274324766325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P07AtanReduced * ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4819802789049166021877) (3274324766325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2455743574743750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3274324766325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14459408367147498065631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4819802789049166021877 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-296329658333646478123 : Int) * 3274324766325000000000 * (14459408367147498065631 : Int) = (-1185318633334585912492 : Int) * 2455743574743750000000 * (4819802789049166021877 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P07AtanReduced - ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P07AtanReduced * ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1185318633334585912492) (14459408367147498065631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P07AtanRatio = N3.frac (-1185318633334585912492) (14459408367147498065631) := by simp only [q11EdgeS005G018082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (14459408367147498065631 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (14459408367147498065631 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1185318633334585912492 : Int) * 14459408367147498065631 = (-1185318633334585912492 : Int) * 14459408367147498065631 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P07AtanReduced - ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P07AtanReduced * ((q11EdgeS005G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P07AtanDown_exact : rdn q11EdgeS005G018082P07AtanRatio = q11EdgeS005G018082P07AtanDown := by
  have hBridge1 : q11EdgeS005G018082P07AtanRatio = N3.frac (-1185318633334585912492) (14459408367147498065631) := by simp only [q11EdgeS005G018082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14459408367147498065631 : Nat) := by decide +kernel
  have hInt3 : (-90133122109 : Int) * 14459408367147498065631 ≤ (-1185318633334585912492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1185318633334585912492 : Int) * 1099511627776 < ((-90133122109 : Int)+1) * 14459408367147498065631 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P07AtanRatio) = N3.frac (-90133122109) 1099511627776 := root129_rdn_cert (-90133122109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-90133122109 : Int) * 1099511627776 = (-90133122109 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P07AtanRatio) = q11EdgeS005G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P07AtanUp_exact : rup q11EdgeS005G018082P07AtanRatio = q11EdgeS005G018082P07AtanUp := by
  have hBridge1 : q11EdgeS005G018082P07AtanRatio = N3.frac (-1185318633334585912492) (14459408367147498065631) := by simp only [q11EdgeS005G018082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14459408367147498065631 : Nat) := by decide +kernel
  have hInt3 : ((-90133122108 : Int)-1) * 14459408367147498065631 < (-1185318633334585912492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1185318633334585912492 : Int) * 1099511627776 ≤ (-90133122108 : Int) * 14459408367147498065631 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P07AtanRatio) = N3.frac (-90133122108) 1099511627776 := root129_rup_cert (-90133122108 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P07AtanUp = N3.frac (-22533280527) (274877906944) := by simp only [q11EdgeS005G018082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-90133122108 : Int) * 274877906944 = (-22533280527 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P07AtanRatio) = q11EdgeS005G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P07AtanH0 : Rat := ((8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G018082P07AtanH1 : Rat := ((2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G018082P07AtanH2 : Rat := ((1218578326588221133153582951274544028824038574564914170644283661697107130493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G018082P07AtanH3 : Rat := ((143936580796628769982629258156013275535088951369455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G018082P07AtanH4 : Rat := ((13225068198450877780297007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P07AtanP1 : Rat := ((8123979701115904607881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P07AtanP2 : Rat := ((65999046184143262764368651125290048367310161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P07AtanP3 : Rat := ((536174911492990968342133202013239257280541572393446469469411978841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P07AtanP4 : Rat := ((4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P07AtanP5 : Rat := ((35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P07AtanP6 : Rat := ((287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P07AtanH6_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 6 0 = q11EdgeS005G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P07AtanH5_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 5 1 = q11EdgeS005G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8123979701115904607881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH6)) = q11EdgeS005G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 5 0 q11EdgeS005G018082P07AtanH6 q11EdgeS005G018082P07AtanH5 q11EdgeS005G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2e4ab153c6a46ae : q11EdgeS005G018082P07AtanH4 = N3.frac (13225068198450877780297007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanH4_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 4 2 = q11EdgeS005G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH4 = N3.frac (13225068198450877780297007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2e4ab153c6a46ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8123979701115904607881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8123979701115904607881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH5) = N3.frac (-8123979701115904607881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8123979701115904607881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13225068198450877780297007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH5)) = N3.frac (13225068198450877780297007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13225068198450877780297007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13225068198450877780297007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH5)) = q11EdgeS005G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 4 1 q11EdgeS005G018082P07AtanH5 q11EdgeS005G018082P07AtanH4 q11EdgeS005G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a2b4bf6516c9c488 : q11EdgeS005G018082P07AtanH3 = N3.frac (143936580796628769982629258156013275535088951369455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanH3_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 3 3 = q11EdgeS005G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH3 = N3.frac (143936580796628769982629258156013275535088951369455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2b4bf6516c9c488
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH4 = N3.frac (13225068198450877780297007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2e4ab153c6a46ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8123979701115904607881 : Int) * (13225068198450877780297007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-107440185590088417076505754699820487264052912167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH4) = N3.frac (-107440185590088417076505754699820487264052912167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-107440185590088417076505754699820487264052912167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143936580796628769982629258156013275535088951369455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH4)) = N3.frac (143936580796628769982629258156013275535088951369455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143936580796628769982629258156013275535088951369455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143936580796628769982629258156013275535088951369455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH4)) = q11EdgeS005G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 3 2 q11EdgeS005G018082P07AtanH4 q11EdgeS005G018082P07AtanH3 q11EdgeS005G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6683b207e262dd2e : q11EdgeS005G018082P07AtanH2 = N3.frac (1218578326588221133153582951274544028824038574564914170644283661697107130493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanH2_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 2 4 = q11EdgeS005G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH2 = N3.frac (1218578326588221133153582951274544028824038574564914170644283661697107130493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6683b207e262dd2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH3 = N3.frac (143936580796628769982629258156013275535088951369455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2b4bf6516c9c488
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8123979701115904607881 : Int) * (143936580796628769982629258156013275535088951369455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1169337860639841449528443348059700528881553193977953466797887159735674855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH3) = N3.frac (-1169337860639841449528443348059700528881553193977953466797887159735674855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1169337860639841449528443348059700528881553193977953466797887159735674855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218578326588221133153582951274544028824038574564914170644283661697107130493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH3)) = N3.frac (1218578326588221133153582951274544028824038574564914170644283661697107130493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218578326588221133153582951274544028824038574564914170644283661697107130493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218578326588221133153582951274544028824038574564914170644283661697107130493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH3)) = q11EdgeS005G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 2 3 q11EdgeS005G018082P07AtanH3 q11EdgeS005G018082P07AtanH2 q11EdgeS005G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c4c145ae3e32889 : q11EdgeS005G018082P07AtanH1 = N3.frac (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanH1_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 1 5 = q11EdgeS005G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH1 = N3.frac (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c4c145ae3e32889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH2 = N3.frac (1218578326588221133153582951274544028824038574564914170644283661697107130493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6683b207e262dd2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8123979701115904607881 : Int) * (1218578326588221133153582951274544028824038574564914170644283661697107130493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9899705589422495914554418938565551289114931035444257781653175116442195557490628183544840263215333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH2) = N3.frac (-9899705589422495914554418938565551289114931035444257781653175116442195557490628183544840263215333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9899705589422495914554418938565551289114931035444257781653175116442195557490628183544840263215333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH2)) = N3.frac (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH2)) = q11EdgeS005G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 1 4 q11EdgeS005G018082P07AtanH2 q11EdgeS005G018082P07AtanH1 q11EdgeS005G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd24cf978bfc03d8 : q11EdgeS005G018082P07AtanH0 = N3.frac (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanH0_exact : hsum (-q11EdgeS005G018082P07AtanDown ^ 2) 0 6 = q11EdgeS005G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge8 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (-8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P07AtanH0 = N3.frac (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd24cf978bfc03d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P07AtanH1 = N3.frac (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c4c145ae3e32889
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8123979701115904607881 : Int) * (2457165320899228649251695651687267141077008792286489691507179881918221587719149207092976370148529947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19961961189271281396096040945044203722857088160360994242444436421567297460760222402647042484762363134509869924235620712307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH1) = N3.frac (-19961961189271281396096040945044203722857088160360994242444436421567297460760222402647042484762363134509869924235620712307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19961961189271281396096040945044203722857088160360994242444436421567297460760222402647042484762363134509869924235620712307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH1)) = N3.frac (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P07AtanDown ^ 2)) * q11EdgeS005G018082P07AtanH1)) = q11EdgeS005G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P07AtanDown ^ 2) 0 5 q11EdgeS005G018082P07AtanH1 q11EdgeS005G018082P07AtanH0 q11EdgeS005G018082P07AtanH1_exact hBridge33
theorem q11EdgeS005G018082P07AtanP0_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d2e3d80281ca68b : q11EdgeS005G018082P07AtanP1 = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP1_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP1 = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d2e3d80281ca68b
  have hBridge2 : q11EdgeS005G018082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP0 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8123979701115904607881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8123979701115904607881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP0 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 0 q11EdgeS005G018082P07AtanP0 q11EdgeS005G018082P07AtanP1 q11EdgeS005G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f6602d3feb54335 : q11EdgeS005G018082P07AtanP2 = N3.frac (65999046184143262764368651125290048367310161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP2_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP2 = N3.frac (65999046184143262764368651125290048367310161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f6602d3feb54335
  have hBridge2 : q11EdgeS005G018082P07AtanP1 = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d2e3d80281ca68b
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8123979701115904607881 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (65999046184143262764368651125290048367310161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP1 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (65999046184143262764368651125290048367310161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65999046184143262764368651125290048367310161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (65999046184143262764368651125290048367310161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP1 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 1 q11EdgeS005G018082P07AtanP1 q11EdgeS005G018082P07AtanP2 q11EdgeS005G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b423980bc08b51fe : q11EdgeS005G018082P07AtanP3 = N3.frac (536174911492990968342133202013239257280541572393446469469411978841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP3_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP3 = N3.frac (536174911492990968342133202013239257280541572393446469469411978841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b423980bc08b51fe
  have hBridge2 : q11EdgeS005G018082P07AtanP2 = N3.frac (65999046184143262764368651125290048367310161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f6602d3feb54335
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65999046184143262764368651125290048367310161 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (536174911492990968342133202013239257280541572393446469469411978841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP2 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (536174911492990968342133202013239257280541572393446469469411978841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (536174911492990968342133202013239257280541572393446469469411978841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (536174911492990968342133202013239257280541572393446469469411978841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP2 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 2 q11EdgeS005G018082P07AtanP2 q11EdgeS005G018082P07AtanP3 q11EdgeS005G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea0cefa00bfe9a83 : q11EdgeS005G018082P07AtanP4 = N3.frac (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP4_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP4 = N3.frac (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea0cefa00bfe9a83
  have hBridge2 : q11EdgeS005G018082P07AtanP3 = N3.frac (536174911492990968342133202013239257280541572393446469469411978841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b423980bc08b51fe
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (536174911492990968342133202013239257280541572393446469469411978841 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP3 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP3 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 3 q11EdgeS005G018082P07AtanP3 q11EdgeS005G018082P07AtanP4 q11EdgeS005G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40062110a7b29747 : q11EdgeS005G018082P07AtanP5 = N3.frac (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP5_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP5 = N3.frac (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40062110a7b29747
  have hBridge2 : q11EdgeS005G018082P07AtanP4 = N3.frac (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea0cefa00bfe9a83
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4355874097216675373460048754659257492833851652296717948759200744208541540072210373845921 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP4 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP4 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 4 q11EdgeS005G018082P07AtanP4 q11EdgeS005G018082P07AtanP5 q11EdgeS005G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52bd299af6d10665 : q11EdgeS005G018082P07AtanP6 = N3.frac (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanP6_exact : (q11EdgeS005G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P07AtanP6 = N3.frac (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52bd299af6d10665
  have hBridge2 : q11EdgeS005G018082P07AtanP5 = N3.frac (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40062110a7b29747
  have hBridge3 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90133122109 : Int) * (-90133122109 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8123979701115904607881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P07AtanDown ^ 2) = (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanDown) := pow_two q11EdgeS005G018082P07AtanDown
  have hBridge10 : (q11EdgeS005G018082P07AtanDown ^ 2) = N3.frac (8123979701115904607881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35387032746404837211912933849977493228642287400377365387884480029848474595110369540218852897455172891416303401 : Int) * (8123979701115904607881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P07AtanP5 * (q11EdgeS005G018082P07AtanDown ^ 2)) = N3.frac (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P07AtanP5 * (q11EdgeS005G018082P07AtanDown ^ 2)) = q11EdgeS005G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P07AtanDown ^ 2) 5 q11EdgeS005G018082P07AtanP5 q11EdgeS005G018082P07AtanP6 q11EdgeS005G018082P07AtanP5_exact hBridge19
def q11EdgeS005G018082P07AtanSeries : QI := ⟨((-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421 : Rat) / (45045 * 2 ^ 520)), ((-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G018082P07AtanShifted : QI := ⟨((8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P07AtanPositive : QI := ⟨((8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G018082P07AtanValue : QI := ⟨((-77200614685 : Rat) / 137438953472), ((-308802458739 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c4f1c30cec1c6720 : q11EdgeS005G018082P07AtanSeries.lo = N3.frac (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_875552f2be048603 : q11EdgeS005G018082P07AtanSeries.hi = N3.frac (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanSeries_exact : atser q11EdgeS005G018082P07AtanRatio = q11EdgeS005G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P07AtanRatio q11EdgeS005G018082P07AtanDown q11EdgeS005G018082P07AtanUp q11EdgeS005G018082P07AtanH0 q11EdgeS005G018082P07AtanP6 q11EdgeS005G018082P07AtanSeries
    q11EdgeS005G018082P07AtanDown_exact q11EdgeS005G018082P07AtanUp_exact q11EdgeS005G018082P07AtanH0_exact q11EdgeS005G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07AtanDown = N3.frac (-90133122109) (1099511627776) := by simp only [q11EdgeS005G018082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P07AtanUp = N3.frac (-22533280527) (274877906944) := by simp only [q11EdgeS005G018082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P07AtanH0 = N3.frac (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd24cf978bfc03d8
  have hBridge7 : q11EdgeS005G018082P07AtanP6 = N3.frac (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52bd299af6d10665
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-90133122109 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-90133122109 : Int) * (8927533866381866981761663890045391940829573483992898477715790233991776712827594516989074106630915222790894620961334443835533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-804666500110829706690519327336477261355556449591120475380797536557810492959152203264515091471814368370238644644459228393815698202099097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) = N3.frac (-804666500110829706690519327336477261355556449591120475380797536557810492959152203264515091471814368370238644644459228393815698202099097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082P07AtanDown) = N3.frac (90133122109) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-90133122109) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (90133122109 : Int) * (287483535714516698392334269146101340196148827664214893150189152482139493842475998623138921657906931531314688486935930737423431703281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) = N3.frac (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat)) = N3.frac (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-804666500110829706690519327336477261355556449591120475380797536557810492959152203264515091471814368370238644644459228393815698202099097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) - (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat))) = N3.frac (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-804666500110829706690519327336477261355556449591120475380797536557810492959152203264515091471814368370238644644459228393815698202099097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25911788628883596140115788670490823257188032295395878213922386557119899440075342794801096298662710185069489174698292696415752585749648228939629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12646167406117868926145899502683491509329722056925077125912894246349522378864793441211593009090442969441697910561604949301358614190771219833269554603565053185451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) + (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat))) = N3.frac (-12646167406117868926145899502683491509329722056925077125912894246349522378864793441211593009090442969441697910561604949301358614190771219833269554603565053185451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-22533280527 : Int) * 1099511627776 - (-90133122109 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082P07AtanUp - q11EdgeS005G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12646167406117868926145899502683491509329722056925077125912894246349522378864793441211593009090442969441697910561604949301358614190771219833269554603565053185451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) + (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P07AtanUp - q11EdgeS005G018082P07AtanDown)) = N3.frac (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082P07AtanSeries.lo = N3.frac (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f1c30cec1c6720
  have hBridge53 : q11EdgeS005G018082P07AtanSeries.hi = N3.frac (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_875552f2be048603
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) - (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat))) = q11EdgeS005G018082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082P07AtanDown * q11EdgeS005G018082P07AtanH0) + (((-q11EdgeS005G018082P07AtanDown) * q11EdgeS005G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P07AtanUp - q11EdgeS005G018082P07AtanDown)) = q11EdgeS005G018082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_65e0d6adb36eec23 : q11EdgeS005G018082P07AtanShifted.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e71d6f3c2221f7c : q11EdgeS005G018082P07AtanShifted.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanShifted_exact : atanS q11EdgeS005G018082P07AtanReduced = q11EdgeS005G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P07AtanReduced q11EdgeS005G018082P07AtanRatio q11EdgeS005G018082P07AtanIndex q11EdgeS005G018082P07AtanSeries q11EdgeS005G018082P07AtanShifted
    q11EdgeS005G018082P07AtanIndex_exact q11EdgeS005G018082P07AtanRatio_exact q11EdgeS005G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P07AtanSeries.lo = N3.frac (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f1c30cec1c6720
  have hBridge9 : q11EdgeS005G018082P07AtanSeries.hi = N3.frac (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_875552f2be048603
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12646167406118048494841097666004742511745208558330249438976701339785544861003634282114712731216010941039047643143187480861339273359157380998688799665791604814421 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G018082P07AtanSeries.lo) = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12646167405977249762696915632620907462113688880682631522576550620859071653618468571236456666732123781029202914720710545188994852862445765768796013791943212207531 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G018082P07AtanSeries.hi) = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P07AtanShifted.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65e0d6adb36eec23
  have hBridge21 : q11EdgeS005G018082P07AtanShifted.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e71d6f3c2221f7c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G018082P07AtanSeries.lo) = q11EdgeS005G018082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G018082P07AtanSeries.hi) = q11EdgeS005G018082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cf027d9463bb9e39 : q11EdgeS005G018082P07AtanPositive.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ed3f7297f2af9a8 : q11EdgeS005G018082P07AtanPositive.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P07AtanPositive_exact : atanP q11EdgeS005G018082P07AtanMagnitude = q11EdgeS005G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P07AtanMagnitude q11EdgeS005G018082P07AtanReduced q11EdgeS005G018082P07AtanShifted q11EdgeS005G018082P07AtanPositive
    q11EdgeS005G018082P07AtanReduced_exact q11EdgeS005G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07AtanMagnitude = N3.frac (1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1545478022724166021877 : Int) * 1 ≤ (1 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P07AtanShifted.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65e0d6adb36eec23
  have hBridge10 : q11EdgeS005G018082P07AtanShifted.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e71d6f3c2221f7c
  have hBridge11 : q11EdgeS005G018082P07AtanPositive.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf027d9463bb9e39
  have hBridge12 : q11EdgeS005G018082P07AtanPositive.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed3f7297f2af9a8
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P07AtanShifted.lo = q11EdgeS005G018082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P07AtanShifted.hi = q11EdgeS005G018082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P07AtanValue_exact : atanI q11EdgeS005G018082P07AtanArgument = q11EdgeS005G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P07AtanArgument q11EdgeS005G018082P07AtanMagnitude q11EdgeS005G018082P07AtanPositive q11EdgeS005G018082P07AtanValue
    q11EdgeS005G018082P07AtanMagnitude_exact q11EdgeS005G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07AtanArgument = N3.frac (-1545478022724166021877) (2455743574743750000000) := by simp only [q11EdgeS005G018082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2455743574743750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1545478022724166021877 : Int) * 1 < (0 : Int) * 2455743574743750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P07AtanPositive.lo = N3.frac (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf027d9463bb9e39
  have hBridge10 : q11EdgeS005G018082P07AtanPositive.hi = N3.frac (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed3f7297f2af9a8
  have hBridge11 : (-q11EdgeS005G018082P07AtanPositive.hi) = N3.frac (-8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-617604917480 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6207957097263296368660474442380001241260879404512826286333094964511175590978788526496723582718547287644489374897391196813028652045671634804063028512459724942454905480281063424 rfl
  have hInt14 : (-8282383617206298023933710469660957888284636292796207671115365009495099572429003694448909605119327418465589229736787722397714246252931619269541341234608163356574383610729951301 : Int) * 1099511627776 < ((-617604917480 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8537030896004874684813938546979919139898984691888159057894391003077859094926068005974966548163487988241679693755203143047990480065269118204655324013884467057545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P07AtanPositive.hi)) = N3.frac (-617604917480) 1099511627776 := root129_rdn_cert (-617604917480 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P07AtanPositive.lo) = N3.frac (-8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-617604917478 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6226786255889193048950746038358175177301079965455125502522952766674775731525773006958453410766501623235018929026674157186953282730729973398569146961655482248220609948644540415 rfl
  have hInt19 : (-8282383617192870410456118531767650516483527022853454013284544775628031205093850828644450752272041111279102501266054599964355045139228249856639094201625145366733046544824700859 : Int) * 1099511627776 ≤ (-617604917478 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8518201737378978004523666951001745203858784130945859841704533200914258954379083525513236720115533652651150139625920182674065849380210779610149205564688709751779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P07AtanPositive.lo)) = N3.frac (-617604917478) 1099511627776 := root129_rup_cert (-617604917478 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P07AtanValue.lo = N3.frac (-77200614685) (137438953472) := by simp only [q11EdgeS005G018082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P07AtanValue.hi = N3.frac (-308802458739) (549755813888) := by simp only [q11EdgeS005G018082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-617604917480 : Int) * 137438953472 = (-77200614685 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P07AtanPositive.hi)) = q11EdgeS005G018082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-617604917478 : Int) * 549755813888 = (-308802458739 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P07AtanPositive.lo)) = q11EdgeS005G018082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P07 : EV := ⟨⟨((-38339680881 : Rat) / 1099511627776), ((-38339680547 : Rat) / 1099511627776)⟩, ⟨((358592754869 : Rat) / 2199023255552), ((89648188981 : Rat) / 549755813888)⟩, ⟨((-77200614685 : Rat) / 137438953472), ((-308802458739 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082P07AtU_exact : edge q11EdgeS005G018082P07U q11EdgeS005G018082Y = q11EdgeS005G018082P07 := by
  refine q11Edge082_exact q11EdgeS005G018082P07U q11EdgeS005G018082Y q11EdgeS005G018082P07LogArgument q11EdgeS005G018082P07AtanArgument q11EdgeS005G018082P07LogValue q11EdgeS005G018082P07AtanValue q11EdgeS005G018082P07
    q11EdgeS005G018082P07LogArgument_exact q11EdgeS005G018082P07AtanArgument_exact q11EdgeS005G018082P07LogValue_exact q11EdgeS005G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P07U = N3.frac (-1545478022724166021877) (2464988254959352275625) := by simp only [q11EdgeS005G018082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2464988254959352275625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1545478022724166021877 : Int) * 1 < (0 : Int) * 2464988254959352275625 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P07LogValue.lo = N3.frac (358592754869) (1099511627776) := by simp only [q11EdgeS005G018082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P07LogValue.hi = N3.frac (89648188981) (274877906944) := by simp only [q11EdgeS005G018082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (358592754869 : Int) * (2199023255552 : Int) = (358592754869 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) = N3.frac (358592754869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (89648188981 : Int) * (549755813888 : Int) = (89648188981 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) = N3.frac (89648188981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P07AtanValue.lo = N3.frac (-77200614685) (137438953472) := by simp only [q11EdgeS005G018082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P07AtanValue.hi = N3.frac (-308802458739) (549755813888) := by simp only [q11EdgeS005G018082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((89648188981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-460107624907 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-460107624907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1355141624329539562643526778880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1545478022724166021877 : Int) * (-460107624907 : Int) * (1355141624329539562643526778880000 : Int) = (711086222381582602318177072090439 : Int) * 2464988254959352275625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (711086222381582602318177072090439) (1355141624329539562643526778880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-77200614685 : Int) * (4234817576029811133261021184 : Int) = (-2369811418486959267024609375 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.lo) = N3.frac (-2369811418486959267024609375) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1355141624329539562643526778880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1355141624329539562643526778880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((711086222381582602318177072090439 : Int) * 4234817576029811133261021184 + (-2369811418486959267024609375 : Int) * 1355141624329539562643526778880000) * (1355141624329539562643526778880000 : Int) = (-47253431534244363129697927909561 : Int) * 1355141624329539562643526778880000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.lo)) = N3.frac (-47253431534244363129697927909561) (1355141624329539562643526778880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((358592754869 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1840430500683 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1840430500683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2464988254959352275625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1545478022724166021877 : Int) * (-1840430500683 : Int) * (5420566497318158250574107115520000 : Int) = (2844344891156809723246703441441991 : Int) * 2464988254959352275625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (2844344891156809723246703441441991) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-308802458739 : Int) * (16939270304119244533044084736 : Int) = (-9479245673917140273414140625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.hi) = N3.frac (-9479245673917140273414140625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2844344891156809723246703441441991 : Int) * 16939270304119244533044084736 + (-9479245673917140273414140625 : Int) * 5420566497318158250574107115520000) * (5420566497318158250574107115520000 : Int) = (-189013724496675164245821558558009 : Int) * 5420566497318158250574107115520000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.hi)) = N3.frac (-189013724496675164245821558558009) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1355141624329539562643526778880000 : Nat) := by decide +kernel
  have hInt79 : (-38339680881 : Int) * 1355141624329539562643526778880000 ≤ (-47253431534244363129697927909561 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-47253431534244363129697927909561 : Int) * 1099511627776 < ((-38339680881 : Int)+1) * 1355141624329539562643526778880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.lo))) = N3.frac (-38339680881) 1099511627776 := root129_rdn_cert (-38339680881 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5420566497318158250574107115520000 : Nat) := by decide +kernel
  have hInt83 : ((-38339680547 : Int)-1) * 5420566497318158250574107115520000 < (-189013724496675164245821558558009 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-189013724496675164245821558558009 : Int) * 1099511627776 ≤ (-38339680547 : Int) * 5420566497318158250574107115520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.hi))) = N3.frac (-38339680547) 1099511627776 := root129_rup_cert (-38339680547 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P07.g.lo = N3.frac (-38339680881) (1099511627776) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-38339680881 : Int) * 1099511627776 = (-38339680881 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.lo))) = q11EdgeS005G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P07.g.hi = N3.frac (-38339680547) (1099511627776) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-38339680547 : Int) * 1099511627776 = (-38339680547 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P07AtanValue.hi))) = q11EdgeS005G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P07.l.lo = N3.frac (358592754869) (2199023255552) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (358592754869 : Int) * 2199023255552 = (358592754869 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.lo) = q11EdgeS005G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P07.l.hi = N3.frac (89648188981) (549755813888) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (89648188981 : Int) * 549755813888 = (89648188981 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P07LogValue.hi) = q11EdgeS005G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P07.a.lo = N3.frac (-77200614685) (137438953472) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-77200614685 : Int) * 137438953472 = (-77200614685 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P07AtanValue.lo = q11EdgeS005G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P07.a.hi = N3.frac (-308802458739) (549755813888) := by simp only [q11EdgeS005G018082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-308802458739 : Int) * 549755813888 = (-308802458739 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P07AtanValue.hi = q11EdgeS005G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P07_exact : edge (q11EdgeS005G018082X - pinnedEdge 7) q11EdgeS005G018082Y = q11EdgeS005G018082P07 := by
  rw [q11EdgeS005G018082P07U_exact]
  exact q11EdgeS005G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
