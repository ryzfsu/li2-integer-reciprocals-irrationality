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

def q11EdgeS005G010082P07U : Rat := ((-218464322008837529293 : Rat) / 1424356431939176230625)
def q11EdgeS005G010082P07LogArgument : Rat := ((2667667325448427348078230433116004633079849 : Rat) / 2028791245206501169748167790920983187890625)
def q11EdgeS005G010082P07AtanArgument : Rat := ((-218464322008837529293 : Rat) / 1618623077018750000000)
theorem q11EdgeS005G010082P07U_exact : q11EdgeS005G010082X - pinnedEdge 7 = q11EdgeS005G010082P07U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (36 : Int) * 11394851455513409845000) * (1424356431939176230625 : Int) = (-218464322008837529293 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 7) = N3.frac (-218464322008837529293) (1424356431939176230625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P07U = N3.frac (-218464322008837529293) (1424356431939176230625) := by simp only [q11EdgeS005G010082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-218464322008837529293 : Int) * 1424356431939176230625 = (-218464322008837529293 : Int) * 1424356431939176230625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 7) = q11EdgeS005G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P07LogArgument_exact : q11EdgeS005G010082P07U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P07LogArgument := by
  have hBridge1 : q11EdgeS005G010082P07U = N3.frac (-218464322008837529293) (1424356431939176230625) := by simp only [q11EdgeS005G010082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-218464322008837529293 : Int) * (-218464322008837529293 : Int) * (2028791245206501169748167790920983187890625 : Int) = (47726659990781053690378870616004633079849 : Int) * 1424356431939176230625 * 1424356431939176230625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07U * q11EdgeS005G010082P07U) = N3.frac (47726659990781053690378870616004633079849) (2028791245206501169748167790920983187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07U ^ 2) = (q11EdgeS005G010082P07U * q11EdgeS005G010082P07U) := pow_two q11EdgeS005G010082P07U
  have hBridge8 : (q11EdgeS005G010082P07U ^ 2) = N3.frac (47726659990781053690378870616004633079849) (2028791245206501169748167790920983187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((47726659990781053690378870616004633079849 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 2028791245206501169748167790920983187890625) * (2028791245206501169748167790920983187890625 : Int) = (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P07U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P07LogArgument = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := by simp only [q11EdgeS005G010082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 = (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P07U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P07AtanArgument_exact : q11EdgeS005G010082P07U / q11EdgeS005G010082Y = q11EdgeS005G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P07U = N3.frac (-218464322008837529293) (1424356431939176230625) := by simp only [q11EdgeS005G010082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-218464322008837529293 : Int) * 2278970291102681969 * (1618623077018750000000 : Int) = (-218464322008837529293 : Int) * 1424356431939176230625 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07U / q11EdgeS005G010082Y) = N3.frac (-218464322008837529293) (1618623077018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P07AtanArgument = N3.frac (-218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-218464322008837529293 : Int) * 1618623077018750000000 = (-218464322008837529293 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P07U / q11EdgeS005G010082Y) = q11EdgeS005G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P07LogK : Int := 0
def q11EdgeS005G010082P07LogDown : Rat := ((722876552799 : Rat) / 549755813888)
def q11EdgeS005G010082P07LogUp : Rat := ((1445753105599 : Rat) / 1099511627776)
def q11EdgeS005G010082P07LogY : Rat := ((173120738911 : Rat) / 1272632366687)
theorem q11EdgeS005G010082P07LogK_exact : logRed q11EdgeS005G010082P07LogArgument = q11EdgeS005G010082P07LogK := by
  have hBridge1 : q11EdgeS005G010082P07LogArgument = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := by simp only [q11EdgeS005G010082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2028791245206501169748167790920983187890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-418318769870717990868434506196842922914851 : Int) * 2667667325448427348078230433116004633079849 + (550049354088329871571079496771764464556188 : Int) * 2028791245206501169748167790920983187890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P07LogArgument.num = (2667667325448427348078230433116004633079849 : Int) ∧ q11EdgeS005G010082P07LogArgument.den = (2028791245206501169748167790920983187890625 : Nat) := N3.canonical hInt2 (-418318769870717990868434506196842922914851) (550049354088329871571079496771764464556188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2667667325448427348078230433116004633079849 := by decide +kernel
  have hInt6 : (2667667325448427348078230433116004633079849 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2667667325448427348078230433116004633079849 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2028791245206501169748167790920983187890625 := by decide +kernel
  have hInt9 : (2028791245206501169748167790920983187890625 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2028791245206501169748167790920983187890625 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2667667325448427348078230433116004633079849 : Int) * 1 * (2028791245206501169748167790920983187890625 : Int) = (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P07LogArgument / pow2z (0 : Int)) = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2028791245206501169748167790920983187890625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2667667325448427348078230433116004633079849 : Int) * 3 ≤ (4 : Int) * 2028791245206501169748167790920983187890625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2028791245206501169748167790920983187890625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2028791245206501169748167790920983187890625 ≤ (2667667325448427348078230433116004633079849 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2667667325448427348078230433116004633079849 : Int) - (Nat.log2 2028791245206501169748167790920983187890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G010082P07LogDown_exact : rdn (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK) = q11EdgeS005G010082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogArgument = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := by simp only [q11EdgeS005G010082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2667667325448427348078230433116004633079849 : Int) * 1 * (2028791245206501169748167790920983187890625 : Int) = (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK) = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2028791245206501169748167790920983187890625 : Nat) := by decide +kernel
  have hInt17 : (1445753105598 : Int) * 2028791245206501169748167790920983187890625 ≤ (2667667325448427348078230433116004633079849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2667667325448427348078230433116004633079849 : Int) * 1099511627776 < ((1445753105598 : Int)+1) * 2028791245206501169748167790920983187890625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK)) = N3.frac (1445753105598) 1099511627776 := root129_rdn_cert (1445753105598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P07LogDown = N3.frac (722876552799) (549755813888) := by simp only [q11EdgeS005G010082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1445753105598 : Int) * 549755813888 = (722876552799 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK)) = q11EdgeS005G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P07LogUp_exact : rup (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK) = q11EdgeS005G010082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogArgument = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := by simp only [q11EdgeS005G010082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2028791245206501169748167790920983187890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2667667325448427348078230433116004633079849 : Int) * 1 * (2028791245206501169748167790920983187890625 : Int) = (2667667325448427348078230433116004633079849 : Int) * 2028791245206501169748167790920983187890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK) = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2028791245206501169748167790920983187890625 : Nat) := by decide +kernel
  have hInt17 : ((1445753105599 : Int)-1) * 2028791245206501169748167790920983187890625 < (2667667325448427348078230433116004633079849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2667667325448427348078230433116004633079849 : Int) * 1099511627776 ≤ (1445753105599 : Int) * 2028791245206501169748167790920983187890625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK)) = N3.frac (1445753105599) 1099511627776 := root129_rup_cert (1445753105599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P07LogUp = N3.frac (1445753105599) (1099511627776) := by simp only [q11EdgeS005G010082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1445753105599 : Int) * 1099511627776 = (1445753105599 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P07LogArgument / pow2z q11EdgeS005G010082P07LogK)) = q11EdgeS005G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P07LogY_exact : logCoordinate q11EdgeS005G010082P07LogDown = q11EdgeS005G010082P07LogY := by
  have hBridge1 : q11EdgeS005G010082P07LogDown = N3.frac (722876552799) (549755813888) := by simp only [q11EdgeS005G010082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((722876552799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (173120738911 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P07LogDown - (1 : Rat)) = N3.frac (173120738911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((722876552799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1272632366687 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P07LogDown + (1 : Rat)) = N3.frac (1272632366687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173120738911 : Int) * 549755813888 * (1272632366687 : Int) = (173120738911 : Int) * 549755813888 * (1272632366687 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P07LogDown - (1 : Rat)) / (q11EdgeS005G010082P07LogDown + (1 : Rat))) = N3.frac (173120738911) (1272632366687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P07LogDown = ((q11EdgeS005G010082P07LogDown - (1 : Rat)) / (q11EdgeS005G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P07LogDown = N3.frac (173120738911) (1272632366687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173120738911 : Int) * 1272632366687 = (173120738911 : Int) * 1272632366687 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P07LogDown = q11EdgeS005G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P07LogH0 : Rat := ((38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332 : Rat) / 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785)
def q11EdgeS005G010082P07LogH1 : Rat := ((8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107 : Rat) / 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265)
def q11EdgeS005G010082P07LogH2 : Rat := ((2983573002486357645813074796584231652380920446159328594155665803116465385312 : Rat) / 14720447927143745141550638494207632008647010621000986336889009857098937594185)
def q11EdgeS005G010082P07LogH3 : Rat := ((263479319297199992391761695896080510171700327094895 : Rat) / 1817795785480267556065319231996447045084347870769973)
def q11EdgeS005G010082P07LogH4 : Rat := ((18085261660302718766108948 : Rat) / 160339720933196127908240931)
def q11EdgeS005G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P07LogP1 : Rat := ((29970790241090629465921 : Rat) / 1619593140739354827355969)
def q11EdgeS005G010082P07LogP2 : Rat := ((898248267675453311506552511454015125700378241 : Rat) / 2623081941529967613369869021639894725951439928961)
def q11EdgeS005G010082P07LogP3 : Rat := ((26921210414924039624515606799623446947612303101364827042049519424961 : Rat) / 4248325520099204947056461325889648487344014609235493892320060564819318209)
def q11EdgeS005G010082P07LogP4 : Rat := ((806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081 : Rat) / 6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521)
def q11EdgeS005G010082P07LogP5 : Rat := ((24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601 : Rat) / 11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849)
def q11EdgeS005G010082P07LogP6 : Rat := ((724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521 : Rat) / 18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681)
theorem q11EdgeS005G010082P07LogH6_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 6 0 = q11EdgeS005G010082P07LogH6 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P07LogH5_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 5 1 = q11EdgeS005G010082P07LogH5 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1619593140739354827355969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH6)) = q11EdgeS005G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 5 0 q11EdgeS005G010082P07LogH6 q11EdgeS005G010082P07LogH5 q11EdgeS005G010082P07LogH6_exact hBridge32
theorem q11EdgeS005G010082P07LogH4_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 4 2 = q11EdgeS005G010082P07LogH4 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH4 = N3.frac (18085261660302718766108948) (160339720933196127908240931) := by simp only [q11EdgeS005G010082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17815524548132903100915659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (1 : Int) * (17815524548132903100915659 : Int) = (29970790241090629465921 : Int) * 1619593140739354827355969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH5) = N3.frac (29970790241090629465921) (17815524548132903100915659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17815524548132903100915659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (160339720933196127908240931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17815524548132903100915659 + (29970790241090629465921 : Int) * 9) * (160339720933196127908240931 : Int) = (18085261660302718766108948 : Int) * 9 * 17815524548132903100915659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH5)) = N3.frac (18085261660302718766108948) (160339720933196127908240931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160339720933196127908240931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (160339720933196127908240931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18085261660302718766108948 : Int) * 160339720933196127908240931 = (18085261660302718766108948 : Int) * 160339720933196127908240931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH5)) = q11EdgeS005G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 4 1 q11EdgeS005G010082P07LogH5 q11EdgeS005G010082P07LogH4 q11EdgeS005G010082P07LogH5_exact hBridge32
theorem q11EdgeS005G010082P07LogH3_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 3 3 = q11EdgeS005G010082P07LogH3 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH3 = N3.frac (263479319297199992391761695896080510171700327094895) (1817795785480267556065319231996447045084347870769973) := by simp only [q11EdgeS005G010082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH4 = N3.frac (18085261660302718766108948) (160339720933196127908240931) := by simp only [q11EdgeS005G010082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (160339720933196127908240931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (259685112211466793723617033142349577869192552967139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (18085261660302718766108948 : Int) * (259685112211466793723617033142349577869192552967139 : Int) = (542029583676171238306380393390133186072539161108 : Int) * 1619593140739354827355969 * 160339720933196127908240931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH4) = N3.frac (542029583676171238306380393390133186072539161108) (259685112211466793723617033142349577869192552967139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (259685112211466793723617033142349577869192552967139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1817795785480267556065319231996447045084347870769973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 259685112211466793723617033142349577869192552967139 + (542029583676171238306380393390133186072539161108 : Int) * 7) * (1817795785480267556065319231996447045084347870769973 : Int) = (263479319297199992391761695896080510171700327094895 : Int) * 7 * 259685112211466793723617033142349577869192552967139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH4)) = N3.frac (263479319297199992391761695896080510171700327094895) (1817795785480267556065319231996447045084347870769973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1817795785480267556065319231996447045084347870769973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1817795785480267556065319231996447045084347870769973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (263479319297199992391761695896080510171700327094895 : Int) * 1817795785480267556065319231996447045084347870769973 = (263479319297199992391761695896080510171700327094895 : Int) * 1817795785480267556065319231996447045084347870769973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH4)) = q11EdgeS005G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 3 2 q11EdgeS005G010082P07LogH4 q11EdgeS005G010082P07LogH3 q11EdgeS005G010082P07LogH4_exact hBridge32
theorem q11EdgeS005G010082P07LogH2_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 2 4 = q11EdgeS005G010082P07LogH2 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH2 = N3.frac (2983573002486357645813074796584231652380920446159328594155665803116465385312) (14720447927143745141550638494207632008647010621000986336889009857098937594185) := by simp only [q11EdgeS005G010082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH3 = N3.frac (263479319297199992391761695896080510171700327094895) (1817795785480267556065319231996447045084347870769973) := by simp only [q11EdgeS005G010082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1817795785480267556065319231996447045084347870769973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2944089585428749028310127698841526401729402124200197267377801971419787518837 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (263479319297199992391761695896080510171700327094895 : Int) * (2944089585428749028310127698841526401729402124200197267377801971419787518837 : Int) = (7896683411521723500589419548541050130303664391826265355572766339335573295 : Int) * 1619593140739354827355969 * 1817795785480267556065319231996447045084347870769973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH3) = N3.frac (7896683411521723500589419548541050130303664391826265355572766339335573295) (2944089585428749028310127698841526401729402124200197267377801971419787518837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2944089585428749028310127698841526401729402124200197267377801971419787518837 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14720447927143745141550638494207632008647010621000986336889009857098937594185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2944089585428749028310127698841526401729402124200197267377801971419787518837 + (7896683411521723500589419548541050130303664391826265355572766339335573295 : Int) * 5) * (14720447927143745141550638494207632008647010621000986336889009857098937594185 : Int) = (2983573002486357645813074796584231652380920446159328594155665803116465385312 : Int) * 5 * 2944089585428749028310127698841526401729402124200197267377801971419787518837 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH3)) = N3.frac (2983573002486357645813074796584231652380920446159328594155665803116465385312) (14720447927143745141550638494207632008647010621000986336889009857098937594185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14720447927143745141550638494207632008647010621000986336889009857098937594185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14720447927143745141550638494207632008647010621000986336889009857098937594185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2983573002486357645813074796584231652380920446159328594155665803116465385312 : Int) * 14720447927143745141550638494207632008647010621000986336889009857098937594185 = (2983573002486357645813074796584231652380920446159328594155665803116465385312 : Int) * 14720447927143745141550638494207632008647010621000986336889009857098937594185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH3)) = q11EdgeS005G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 2 3 q11EdgeS005G010082P07LogH3 q11EdgeS005G010082P07LogH2 q11EdgeS005G010082P07LogH3_exact hBridge32
theorem q11EdgeS005G010082P07LogH1_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 1 5 = q11EdgeS005G010082P07LogH1 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH1 = N3.frac (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107) (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265) := by simp only [q11EdgeS005G010082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH2 = N3.frac (2983573002486357645813074796584231652380920446159328594155665803116465385312) (14720447927143745141550638494207632008647010621000986336889009857098937594185) := by simp only [q11EdgeS005G010082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14720447927143745141550638494207632008647010621000986336889009857098937594185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (2983573002486357645813074796584231652380920446159328594155665803116465385312 : Int) * (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) = (89420040626499596094521889622198383992274649552094797508918687273060659910195803135424110037952352 : Int) * 1619593140739354827355969 * 14720447927143745141550638494207632008647010621000986336889009857098937594185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH2) = N3.frac (89420040626499596094521889622198383992274649552094797508918687273060659910195803135424110037952352) (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 + (89420040626499596094521889622198383992274649552094797508918687273060659910195803135424110037952352 : Int) * 3) * (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) = (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107 : Int) * 3 * 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH2)) = N3.frac (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107) (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107 : Int) * 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 = (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107 : Int) * 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH2)) = q11EdgeS005G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 1 4 q11EdgeS005G010082P07LogH2 q11EdgeS005G010082P07LogH1 q11EdgeS005G010082P07LogH2_exact hBridge32
theorem q11EdgeS005G010082P07LogH0_exact : hsum (q11EdgeS005G010082P07LogY ^ 2) 0 6 = q11EdgeS005G010082P07LogH0 := by
  have hBridge1 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge8 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P07LogH0 = N3.frac (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332) (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785) := by simp only [q11EdgeS005G010082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P07LogH1 = N3.frac (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107) (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265) := by simp only [q11EdgeS005G010082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29970790241090629465921 : Int) * (8036465537764120816407734719381966779581002177304697132409779970485346438337813658986790309191099107 : Int) * (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) = (240859222912082069703917972730637075000243534580995359054974781200774447646081263962901012557510757347855422556594390032547 : Int) * 1619593140739354827355969 * 23841136491412863660939638489279305186766182583257807004702583849636857335282853567554098597459440265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH1) = N3.frac (240859222912082069703917972730637075000243534580995359054974781200774447646081263962901012557510757347855422556594390032547) (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 + (240859222912082069703917972730637075000243534580995359054974781200774447646081263962901012557510757347855422556594390032547 : Int) * 1) * (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) = (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332 : Int) * 1 * 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH1)) = N3.frac (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332) (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332 : Int) * 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 = (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332 : Int) * 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P07LogY ^ 2) * q11EdgeS005G010082P07LogH1)) = q11EdgeS005G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 0 5 q11EdgeS005G010082P07LogH1 q11EdgeS005G010082P07LogH0 q11EdgeS005G010082P07LogH1_exact hBridge32
theorem q11EdgeS005G010082P07LogP0_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P07LogP0 := by
  have hBridge1 : q11EdgeS005G010082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P07LogP1_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P07LogP1 := by
  have hBridge1 : q11EdgeS005G010082P07LogP1 = N3.frac (29970790241090629465921) (1619593140739354827355969) := by simp only [q11EdgeS005G010082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29970790241090629465921 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP0 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29970790241090629465921 : Int) * 1619593140739354827355969 = (29970790241090629465921 : Int) * 1619593140739354827355969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP0 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 0 q11EdgeS005G010082P07LogP0 q11EdgeS005G010082P07LogP1 q11EdgeS005G010082P07LogP0_exact hBridge19
theorem q11EdgeS005G010082P07LogP2_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P07LogP2 := by
  have hBridge1 : q11EdgeS005G010082P07LogP2 = N3.frac (898248267675453311506552511454015125700378241) (2623081941529967613369869021639894725951439928961) := by simp only [q11EdgeS005G010082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP1 = N3.frac (29970790241090629465921) (1619593140739354827355969) := by simp only [q11EdgeS005G010082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2623081941529967613369869021639894725951439928961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29970790241090629465921 : Int) * (29970790241090629465921 : Int) * (2623081941529967613369869021639894725951439928961 : Int) = (898248267675453311506552511454015125700378241 : Int) * 1619593140739354827355969 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP1 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (898248267675453311506552511454015125700378241) (2623081941529967613369869021639894725951439928961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2623081941529967613369869021639894725951439928961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2623081941529967613369869021639894725951439928961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (898248267675453311506552511454015125700378241 : Int) * 2623081941529967613369869021639894725951439928961 = (898248267675453311506552511454015125700378241 : Int) * 2623081941529967613369869021639894725951439928961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP1 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 1 q11EdgeS005G010082P07LogP1 q11EdgeS005G010082P07LogP2 q11EdgeS005G010082P07LogP1_exact hBridge19
theorem q11EdgeS005G010082P07LogP3_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P07LogP3 := by
  have hBridge1 : q11EdgeS005G010082P07LogP3 = N3.frac (26921210414924039624515606799623446947612303101364827042049519424961) (4248325520099204947056461325889648487344014609235493892320060564819318209) := by simp only [q11EdgeS005G010082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP2 = N3.frac (898248267675453311506552511454015125700378241) (2623081941529967613369869021639894725951439928961) := by simp only [q11EdgeS005G010082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (2623081941529967613369869021639894725951439928961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4248325520099204947056461325889648487344014609235493892320060564819318209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (898248267675453311506552511454015125700378241 : Int) * (29970790241090629465921 : Int) * (4248325520099204947056461325889648487344014609235493892320060564819318209 : Int) = (26921210414924039624515606799623446947612303101364827042049519424961 : Int) * 2623081941529967613369869021639894725951439928961 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP2 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (26921210414924039624515606799623446947612303101364827042049519424961) (4248325520099204947056461325889648487344014609235493892320060564819318209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4248325520099204947056461325889648487344014609235493892320060564819318209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4248325520099204947056461325889648487344014609235493892320060564819318209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26921210414924039624515606799623446947612303101364827042049519424961 : Int) * 4248325520099204947056461325889648487344014609235493892320060564819318209 = (26921210414924039624515606799623446947612303101364827042049519424961 : Int) * 4248325520099204947056461325889648487344014609235493892320060564819318209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP2 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 2 q11EdgeS005G010082P07LogP2 q11EdgeS005G010082P07LogP3 q11EdgeS005G010082P07LogP2_exact hBridge19
theorem q11EdgeS005G010082P07LogP4_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P07LogP4 := by
  have hBridge1 : q11EdgeS005G010082P07LogP4 = N3.frac (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081) (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521) := by simp only [q11EdgeS005G010082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP3 = N3.frac (26921210414924039624515606799623446947612303101364827042049519424961) (4248325520099204947056461325889648487344014609235493892320060564819318209) := by simp only [q11EdgeS005G010082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (4248325520099204947056461325889648487344014609235493892320060564819318209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26921210414924039624515606799623446947612303101364827042049519424961 : Int) * (29970790241090629465921 : Int) * (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 : Int) = (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081 : Int) * 4248325520099204947056461325889648487344014609235493892320060564819318209 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP3 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081) (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081 : Int) * 6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 = (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081 : Int) * 6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP3 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 3 q11EdgeS005G010082P07LogP3 q11EdgeS005G010082P07LogP4 q11EdgeS005G010082P07LogP3_exact hBridge19
theorem q11EdgeS005G010082P07LogP5_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P07LogP5 := by
  have hBridge1 : q11EdgeS005G010082P07LogP5 = N3.frac (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601) (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849) := by simp only [q11EdgeS005G010082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP4 = N3.frac (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081) (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521) := by simp only [q11EdgeS005G010082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (806849950381952822456581081141301337074859161102690172788756099621356556760319930466254081 : Int) * (29970790241090629465921 : Int) * (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 : Int) = (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601 : Int) * 6880558871980624433171612839618847095747816041344244445801611500616697643660275199871312726539521 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP4 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601) (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601 : Int) * 11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 = (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601 : Int) * 11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP4 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 4 q11EdgeS005G010082P07LogP4 q11EdgeS005G010082P07LogP5 q11EdgeS005G010082P07LogP4_exact hBridge19
theorem q11EdgeS005G010082P07LogP6_exact : (q11EdgeS005G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P07LogP6 := by
  have hBridge1 : q11EdgeS005G010082P07LogP6 = N3.frac (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521) (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681) := by simp only [q11EdgeS005G010082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P07LogP5 = N3.frac (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601) (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849) := by simp only [q11EdgeS005G010082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge10 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge9.trans hBridge8
  have hInt11 : (11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24181930618931890253885607647151201733838909337339971111630885972857157058996173763120505707964471984874516673601 : Int) * (29970790241090629465921 : Int) * (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 : Int) = (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521 : Int) * 11143705953513131961786947984022246742181123321865455029605544815436539971613568928126482635387453496302457177571413750849 * 1619593140739354827355969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P07LogP5 * (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521) (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521 : Int) * 18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 = (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521 : Int) * 18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P07LogP5 * (q11EdgeS005G010082P07LogY ^ 2)) = q11EdgeS005G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07LogY ^ 2) 5 q11EdgeS005G010082P07LogP5 q11EdgeS005G010082P07LogP6 q11EdgeS005G010082P07LogP5_exact hBridge19
def q11EdgeS005G010082P07LogPositive : QI := ⟨((150503493383 : Rat) / 549755813888), ((37625873349 : Rat) / 137438953472)⟩
theorem q11EdgeS005G010082P07LogPositive_exact : logPos q11EdgeS005G010082P07LogArgument q11EdgeS005G010082P07LogK = q11EdgeS005G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P07LogArgument q11EdgeS005G010082P07LogK q11EdgeS005G010082P07LogDown q11EdgeS005G010082P07LogUp q11EdgeS005G010082P07LogY q11EdgeS005G010082P07LogH0 q11EdgeS005G010082P07LogP6 q11EdgeS005G010082P07LogPositive
    q11EdgeS005G010082P07LogDown_exact q11EdgeS005G010082P07LogUp_exact q11EdgeS005G010082P07LogY_exact q11EdgeS005G010082P07LogH0_exact q11EdgeS005G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07LogDown = N3.frac (722876552799) (549755813888) := by simp only [q11EdgeS005G010082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P07LogUp = N3.frac (1445753105599) (1099511627776) := by simp only [q11EdgeS005G010082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P07LogY = N3.frac (173120738911) (1272632366687) := by simp only [q11EdgeS005G010082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P07LogH0 = N3.frac (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332) (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785) := by simp only [q11EdgeS005G010082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P07LogP6 = N3.frac (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521) (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681) := by simp only [q11EdgeS005G010082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (722876552799 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1272632366687 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1272632366687 ≤ (173120738911 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G010082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173120738911 : Int) * (38853800351835084317295692737367722036657835844844797036638187566688385449287097599921163344175037122035869542841543036724332 : Int) * (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) = (6726398626410161571824218303970716300107062370337673213096626170904906378262163054676926453490310234287704615903127701105123164852882452 : Int) * 1272632366687 * 38612941128923002247591774764637084961657592310263801677583212785487611001641016335958262331617526364688014120284948646691785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0) = N3.frac (6726398626410161571824218303970716300107062370337673213096626170904906378262163054676926453490310234287704615903127701105123164852882452) (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6726398626410161571824218303970716300107062370337673213096626170904906378262163054676926453490310234287704615903127701105123164852882452 : Int) * (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) = (13452797252820323143648436607941432600214124740675346426193252341809812756524326109353852906980620468575409231806255402210246329705764904 : Int) * 1 * 49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) = N3.frac (13452797252820323143648436607941432600214124740675346426193252341809812756524326109353852906980620468575409231806255402210246329705764904) (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22968812214383608732068551897787286947003213865862156306565028303445171581609086167838581285245130066436717388348464404367674150247550159767371099713054042847 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173120738911 : Int) * (724751570204614581721770256186778846092051330263903732637981140514143749537774880522751536495780517137671316022784577364172468109851521 : Int) * (22968812214383608732068551897787286947003213865862156306565028303445171581609086167838581285245130066436717388348464404367674150247550159767371099713054042847 : Int) = (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 1272632366687 * 18048269724726180216590268684860536039914001060728356155798608397494997870052617089507869191465482445462125664903908370800219848807302079598967681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) = N3.frac (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631) (22968812214383608732068551897787286947003213865862156306565028303445171581609086167838581285245130066436717388348464404367674150247550159767371099713054042847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1272632366687 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (173120738911 : Int) * (173120738911 : Int) * (1619593140739354827355969 : Int) = (29970790241090629465921 : Int) * 1272632366687 * 1272632366687 := by decide +kernel
  have hBridge36 : (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) = N3.frac (29970790241090629465921) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G010082P07LogY ^ 2) = (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogY) := pow_two q11EdgeS005G010082P07LogY
  have hBridge38 : (q11EdgeS005G010082P07LogY ^ 2) = N3.frac (29970790241090629465921) (1619593140739354827355969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1619593140739354827355969 - (29970790241090629465921 : Int) * 1) * (1619593140739354827355969 : Int) = (1589622350498264197890048 : Int) * 1 * 1619593140739354827355969 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2)) = N3.frac (1589622350498264197890048) (1619593140739354827355969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22968812214383608732068551897787286947003213865862156306565028303445171581609086167838581285245130066436717388348464404367674150247550159767371099713054042847 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1619593140739354827355969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22543771236098139202059424806892199874621814670657508339773107113739523175815980395944280346640929965037381401543290926855923606269834834161405718951702298624 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1589622350498264197890048 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 1619593140739354827355969 * (22543771236098139202059424806892199874621814670657508339773107113739523175815980395944280346640929965037381401543290926855923606269834834161405718951702298624 : Int) = (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 22968812214383608732068551897787286947003213865862156306565028303445171581609086167838581285245130066436717388348464404367674150247550159767371099713054042847 * (1589622350498264197890048 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))) = N3.frac (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631) (22543771236098139202059424806892199874621814670657508339773107113739523175815980395944280346640929965037381401543290926855923606269834834161405718951702298624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (22543771236098139202059424806892199874621814670657508339773107113739523175815980395944280346640929965037381401543290926855923606269834834161405718951702298624 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * (11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 : Int) = (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 1 * 22543771236098139202059424806892199874621814670657508339773107113739523175815980395944280346640929965037381401543290926855923606269834834161405718951702298624 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2)))) = N3.frac (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631) (11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G010082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G010082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G010082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1445753105599 : Int) * 549755813888 - (722876552799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1445753105598 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (722876552799 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1445753105598 : Int) = (1 : Int) * 1099511627776 * (722876552799 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) / q11EdgeS005G010082P07LogDown) = N3.frac (1) (1445753105598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((13452797252820323143648436607941432600214124740675346426193252341809812756524326109353852906980620468575409231806255402210246329705764904 : Int) * 11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 - (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295) * (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) = (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427 : Int) * 49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 * 11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) = N3.frac (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427) (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G010082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427 : Int) * 1 + (0 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) * (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) = (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogK : Rat) * L2.lo)) = N3.frac (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427) (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((13452797252820323143648436607941432600214124740675346426193252341809812756524326109353852906980620468575409231806255402210246329705764904 : Int) * 11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 + (125469527360730367849638061366036923064399871019027510825658282309091084366451702022873487945010106760551356943714259745060382417220078834017233631 : Int) * 49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295) * (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) = (3564144531779056210088272734911434567950828132317024162359516002280856847389811009491671503121612282950809306602492110404753888041485947710800844624006359723037 : Int) * 49140078653647081937746140664954735829402998352333193930248725001576216036336025260402592491138415406381526874280308491063624137590566295 * 11271885618049069601029712403446099937310907335328754169886553556869761587907990197972140173320464982518690700771645463427961803134917417080702859475851149312 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) = N3.frac (3564144531779056210088272734911434567950828132317024162359516002280856847389811009491671503121612282950809306602492110404753888041485947710800844624006359723037) (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1445753105598 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3564144531779056210088272734911434567950828132317024162359516002280856847389811009491671503121612282950809306602492110404753888041485947710800844624006359723037 : Int) * 1445753105598 + (1 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) * (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) = (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 * 1445753105598 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) / q11EdgeS005G010082P07LogDown)) = N3.frac (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357) (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G010082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357 : Int) * 1 + (0 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) * (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Int) = (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) / q11EdgeS005G010082P07LogDown)) + ((q11EdgeS005G010082P07LogK : Rat) * L2.hi)) = N3.frac (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357) (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Nat) := by decide +kernel
  have hInt113 : (301006986766 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 ≤ (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3564144531489221601884985585178770646195282840038260460305562452273586215255810604605168071448774525797835959985618475864773948030396464327022462517426550035427 : Int) * 1099511627776 < ((301006986766 : Int)+1) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogK : Rat) * L2.lo))) = N3.frac (301006986766) 1099511627776 := root129_rdn_cert (301006986766 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 : Nat) := by decide +kernel
  have hInt117 : ((301006986792 : Int)-1) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 < (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (3564144531788061224733191430508168519187359173755215322386294154951817657161649618401644579437774801075312972265624748596693259924404747664984852580279208291357 : Int) * 1099511627776 ≤ (301006986792 : Int) * 13019027888846675389189317825980245427594097972304711066218969358184574634033728678657821900185137054809087759391250510259295882620829616728211802694608077455360 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) / q11EdgeS005G010082P07LogDown)) + ((q11EdgeS005G010082P07LogK : Rat) * L2.hi))) = N3.frac (301006986792) 1099511627776 := root129_rup_cert (301006986792 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G010082P07LogPositive.lo = N3.frac (150503493383) (549755813888) := by simp only [q11EdgeS005G010082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G010082P07LogPositive.hi = N3.frac (37625873349) (137438953472) := by simp only [q11EdgeS005G010082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (301006986766 : Int) * 549755813888 = (150503493383 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogK : Rat) * L2.lo))) = q11EdgeS005G010082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (301006986792 : Int) * 137438953472 = (37625873349 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G010082P07LogY * q11EdgeS005G010082P07LogP6) / ((1 : Rat) - (q11EdgeS005G010082P07LogY ^ 2))))) + ((q11EdgeS005G010082P07LogUp - q11EdgeS005G010082P07LogDown) / q11EdgeS005G010082P07LogDown)) + ((q11EdgeS005G010082P07LogK : Rat) * L2.hi))) = q11EdgeS005G010082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G010082P07LogValue : QI := ⟨((150503493383 : Rat) / 549755813888), ((37625873349 : Rat) / 137438953472)⟩
theorem q11EdgeS005G010082P07LogValue_exact : logI q11EdgeS005G010082P07LogArgument = q11EdgeS005G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P07LogArgument q11EdgeS005G010082P07LogK q11EdgeS005G010082P07LogPositive q11EdgeS005G010082P07LogValue q11EdgeS005G010082P07LogK_exact q11EdgeS005G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07LogArgument = N3.frac (2667667325448427348078230433116004633079849) (2028791245206501169748167790920983187890625) := by simp only [q11EdgeS005G010082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2028791245206501169748167790920983187890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2028791245206501169748167790920983187890625 < (2667667325448427348078230433116004633079849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P07LogPositive.lo = N3.frac (150503493383) (549755813888) := by simp only [q11EdgeS005G010082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P07LogPositive.hi = N3.frac (37625873349) (137438953472) := by simp only [q11EdgeS005G010082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P07LogValue.lo = N3.frac (150503493383) (549755813888) := by simp only [q11EdgeS005G010082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P07LogValue.hi = N3.frac (37625873349) (137438953472) := by simp only [q11EdgeS005G010082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (150503493383 : Int) * 549755813888 = (150503493383 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P07LogPositive.lo = q11EdgeS005G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37625873349 : Int) * 137438953472 = (37625873349 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P07LogPositive.hi = q11EdgeS005G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P07AtanMagnitude : Rat := ((218464322008837529293 : Rat) / 1618623077018750000000)
def q11EdgeS005G010082P07AtanReduced : Rat := ((218464322008837529293 : Rat) / 1618623077018750000000)
def q11EdgeS005G010082P07AtanRatio : Rat := ((-744765788983399882828 : Rat) / 6692956630083837529293)
def q11EdgeS005G010082P07AtanDown : Rat := ((-30587328225 : Rat) / 274877906944)
def q11EdgeS005G010082P07AtanUp : Rat := ((-122349312899 : Rat) / 1099511627776)
def q11EdgeS005G010082P07AtanIndex : Nat := 1
theorem q11EdgeS005G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P07AtanArgument = q11EdgeS005G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P07AtanArgument = N3.frac (-218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-218464322008837529293 : Int) * 1 < (0 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G010082P07AtanArgument) = N3.frac (218464322008837529293) (1618623077018750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-218464322008837529293) (1618623077018750000000))
  have hBridge8 : q11EdgeS005G010082P07AtanMagnitude = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (218464322008837529293 : Int) * 1618623077018750000000 = (218464322008837529293 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G010082P07AtanArgument) = q11EdgeS005G010082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P07AtanMagnitude = q11EdgeS005G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P07AtanMagnitude = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (218464322008837529293 : Int) * 1 ≤ (1 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P07AtanReduced = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (218464322008837529293 : Int) * 1618623077018750000000 = (218464322008837529293 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P07AtanMagnitude = q11EdgeS005G010082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P07AtanIndex_exact : atIdx q11EdgeS005G010082P07AtanReduced = q11EdgeS005G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P07AtanReduced = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1618623077018750000000 ≤ (218464322008837529293 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (218464322008837529293 : Int) * 8 < (3 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G010082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G010082P07AtanIndex]
theorem q11EdgeS005G010082P07AtanRatio_exact : (q11EdgeS005G010082P07AtanReduced - (q11EdgeS005G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P07AtanReduced * ((q11EdgeS005G010082P07AtanIndex : Rat) / 4)) = q11EdgeS005G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P07AtanReduced = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G010082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G010082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((218464322008837529293 : Int) * 4 - (1 : Int) * 1618623077018750000000) * (1618623077018750000000 : Int) = (-186191447245849970707 : Int) * 1618623077018750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P07AtanReduced - ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-186191447245849970707) (1618623077018750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218464322008837529293 : Int) * (1 : Int) * (6474492308075000000000 : Int) = (218464322008837529293 : Int) * 1618623077018750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P07AtanReduced * ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (218464322008837529293) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6474492308075000000000 + (218464322008837529293 : Int) * 1) * (6474492308075000000000 : Int) = (6692956630083837529293 : Int) * 1 * 6474492308075000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P07AtanReduced * ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6692956630083837529293) (6474492308075000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1618623077018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6474492308075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6692956630083837529293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6692956630083837529293 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-186191447245849970707 : Int) * 6474492308075000000000 * (6692956630083837529293 : Int) = (-744765788983399882828 : Int) * 1618623077018750000000 * (6692956630083837529293 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P07AtanReduced - ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P07AtanReduced * ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-744765788983399882828) (6692956630083837529293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P07AtanRatio = N3.frac (-744765788983399882828) (6692956630083837529293) := by simp only [q11EdgeS005G010082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6692956630083837529293 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6692956630083837529293 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-744765788983399882828 : Int) * 6692956630083837529293 = (-744765788983399882828 : Int) * 6692956630083837529293 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P07AtanReduced - ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P07AtanReduced * ((q11EdgeS005G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P07AtanDown_exact : rdn q11EdgeS005G010082P07AtanRatio = q11EdgeS005G010082P07AtanDown := by
  have hBridge1 : q11EdgeS005G010082P07AtanRatio = N3.frac (-744765788983399882828) (6692956630083837529293) := by simp only [q11EdgeS005G010082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6692956630083837529293 : Nat) := by decide +kernel
  have hInt3 : (-122349312900 : Int) * 6692956630083837529293 ≤ (-744765788983399882828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-744765788983399882828 : Int) * 1099511627776 < ((-122349312900 : Int)+1) * 6692956630083837529293 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P07AtanRatio) = N3.frac (-122349312900) 1099511627776 := root129_rdn_cert (-122349312900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-122349312900 : Int) * 274877906944 = (-30587328225 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P07AtanRatio) = q11EdgeS005G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P07AtanUp_exact : rup q11EdgeS005G010082P07AtanRatio = q11EdgeS005G010082P07AtanUp := by
  have hBridge1 : q11EdgeS005G010082P07AtanRatio = N3.frac (-744765788983399882828) (6692956630083837529293) := by simp only [q11EdgeS005G010082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6692956630083837529293 : Nat) := by decide +kernel
  have hInt3 : ((-122349312899 : Int)-1) * 6692956630083837529293 < (-744765788983399882828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-744765788983399882828 : Int) * 1099511627776 ≤ (-122349312899 : Int) * 6692956630083837529293 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P07AtanRatio) = N3.frac (-122349312899) 1099511627776 := root129_rup_cert (-122349312899 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P07AtanUp = N3.frac (-122349312899) (1099511627776) := by simp only [q11EdgeS005G010082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-122349312899 : Int) * 1099511627776 = (-122349312899 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P07AtanRatio) = q11EdgeS005G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P07AtanH0 : Rat := ((188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177 : Rat) / (77 * 2 ^ 380))
def q11EdgeS005G010082P07AtanH1 : Rat := ((2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357 : Rat) / (231 * 2 ^ 304))
def q11EdgeS005G010082P07AtanH2 : Rat := ((32923686407294112307161392612169396180899672002598152957984981428062237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G010082P07AtanH3 : Rat := ((62200226836755190145556208249892790248655005831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G010082P07AtanH4 : Rat := ((822716239153562622754871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P07AtanP1 : Rat := ((935584647943881650625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G010082P07AtanP2 : Rat := ((875318633468276971710448479136574562890625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G010082P07AtanP3 : Rat := ((818934675532137492856805563197413517257655563463965996337890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G010082P07AtanP4 : Rat := ((766182710096771806705222191383819098611989511790863580563871360447515283355712890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G010082P07AtanP5 : Rat := ((716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G010082P07AtanP6 : Rat := ((670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G010082P07AtanH6_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 6 0 = q11EdgeS005G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P07AtanH5_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 5 1 = q11EdgeS005G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-935584647943881650625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH6)) = q11EdgeS005G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 5 0 q11EdgeS005G010082P07AtanH6 q11EdgeS005G010082P07AtanH5 q11EdgeS005G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99a5f319bc4b5d52 : q11EdgeS005G010082P07AtanH4 = N3.frac (822716239153562622754871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanH4_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 4 2 = q11EdgeS005G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH4 = N3.frac (822716239153562622754871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_99a5f319bc4b5d52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-935584647943881650625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-935584647943881650625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH5) = N3.frac (-935584647943881650625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-935584647943881650625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822716239153562622754871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH5)) = N3.frac (822716239153562622754871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822716239153562622754871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822716239153562622754871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH5)) = q11EdgeS005G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 4 1 q11EdgeS005G010082P07AtanH5 q11EdgeS005G010082P07AtanH4 q11EdgeS005G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12d8f6ce5332b5f6 : q11EdgeS005G010082P07AtanH3 = N3.frac (62200226836755190145556208249892790248655005831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanH3_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 3 3 = q11EdgeS005G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH3 = N3.frac (62200226836755190145556208249892790248655005831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12d8f6ce5332b5f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH4 = N3.frac (822716239153562622754871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_99a5f319bc4b5d52
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-935584647943881650625 : Int) * (822716239153562622754871 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-85524520329577803001196343697856536026549375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH4) = N3.frac (-85524520329577803001196343697856536026549375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-85524520329577803001196343697856536026549375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62200226836755190145556208249892790248655005831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH4)) = N3.frac (62200226836755190145556208249892790248655005831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62200226836755190145556208249892790248655005831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62200226836755190145556208249892790248655005831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH4)) = q11EdgeS005G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 3 2 q11EdgeS005G010082P07AtanH4 q11EdgeS005G010082P07AtanH3 q11EdgeS005G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f7ce11cee0d5397 : q11EdgeS005G010082P07AtanH2 = N3.frac (32923686407294112307161392612169396180899672002598152957984981428062237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanH2_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 2 4 = q11EdgeS005G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH2 = N3.frac (32923686407294112307161392612169396180899672002598152957984981428062237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f7ce11cee0d5397
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH3 = N3.frac (62200226836755190145556208249892790248655005831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12d8f6ce5332b5f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-935584647943881650625 : Int) * (62200226836755190145556208249892790248655005831 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-58193577327095183973673995007757761804257985194366467746933279794375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH3) = N3.frac (-58193577327095183973673995007757761804257985194366467746933279794375) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-58193577327095183973673995007757761804257985194366467746933279794375 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32923686407294112307161392612169396180899672002598152957984981428062237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH3)) = N3.frac (32923686407294112307161392612169396180899672002598152957984981428062237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32923686407294112307161392612169396180899672002598152957984981428062237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32923686407294112307161392612169396180899672002598152957984981428062237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH3)) = q11EdgeS005G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 2 3 q11EdgeS005G010082P07AtanH3 q11EdgeS005G010082P07AtanH2 q11EdgeS005G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62e5c1253e55fa3d : q11EdgeS005G010082P07AtanH1 = N3.frac (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanH1_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 1 5 = q11EdgeS005G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH1 = N3.frac (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_62e5c1253e55fa3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH2 = N3.frac (32923686407294112307161392612169396180899672002598152957984981428062237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f7ce11cee0d5397
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-935584647943881650625 : Int) * (32923686407294112307161392612169396180899672002598152957984981428062237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-6160579111276604751770117968682506939431659580460745905076365716646850888390938590957989625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH2) = N3.frac (-6160579111276604751770117968682506939431659580460745905076365716646850888390938590957989625) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-6160579111276604751770117968682506939431659580460745905076365716646850888390938590957989625 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH2)) = N3.frac (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH2)) = q11EdgeS005G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 1 4 q11EdgeS005G010082P07AtanH2 q11EdgeS005G010082P07AtanH1 q11EdgeS005G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8c8af0b6d80591e : q11EdgeS005G010082P07AtanH0 = N3.frac (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanH0_exact : hsum (-q11EdgeS005G010082P07AtanDown ^ 2) 0 6 = q11EdgeS005G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge8 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (-935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P07AtanH0 = N3.frac (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8c8af0b6d80591e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P07AtanH1 = N3.frac (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_62e5c1253e55fa3d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-935584647943881650625 : Int) * (2491146585510257044027414734214306373597114082255051223068495936454657208643258006245071598357 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-776892833727072234165302133005706722657783753755207673732262266067560639330478282421824163516968121169170732674375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH1) = N3.frac (-776892833727072234165302133005706722657783753755207673732262266067560639330478282421824163516968121169170732674375) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-776892833727072234165302133005706722657783753755207673732262266067560639330478282421824163516968121169170732674375 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH1)) = N3.frac (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P07AtanDown ^ 2)) * q11EdgeS005G010082P07AtanH1)) = q11EdgeS005G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P07AtanDown ^ 2) 0 5 q11EdgeS005G010082P07AtanH1 q11EdgeS005G010082P07AtanH0 q11EdgeS005G010082P07AtanH1_exact hBridge33
theorem q11EdgeS005G010082P07AtanP0_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_beb842636acb68b2 : q11EdgeS005G010082P07AtanP1 = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP1_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP1 = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_beb842636acb68b2
  have hBridge2 : q11EdgeS005G010082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP0 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (935584647943881650625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (935584647943881650625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP0 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 0 q11EdgeS005G010082P07AtanP0 q11EdgeS005G010082P07AtanP1 q11EdgeS005G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40e30030afdaf749 : q11EdgeS005G010082P07AtanP2 = N3.frac (875318633468276971710448479136574562890625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP2_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP2 = N3.frac (875318633468276971710448479136574562890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40e30030afdaf749
  have hBridge2 : q11EdgeS005G010082P07AtanP1 = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_beb842636acb68b2
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (935584647943881650625 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (875318633468276971710448479136574562890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP1 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (875318633468276971710448479136574562890625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (875318633468276971710448479136574562890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (875318633468276971710448479136574562890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP1 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 1 q11EdgeS005G010082P07AtanP1 q11EdgeS005G010082P07AtanP2 q11EdgeS005G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d82aca93ae15b683 : q11EdgeS005G010082P07AtanP3 = N3.frac (818934675532137492856805563197413517257655563463965996337890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP3_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP3 = N3.frac (818934675532137492856805563197413517257655563463965996337890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d82aca93ae15b683
  have hBridge2 : q11EdgeS005G010082P07AtanP2 = N3.frac (875318633468276971710448479136574562890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40e30030afdaf749
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (875318633468276971710448479136574562890625 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (818934675532137492856805563197413517257655563463965996337890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP2 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (818934675532137492856805563197413517257655563463965996337890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818934675532137492856805563197413517257655563463965996337890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (818934675532137492856805563197413517257655563463965996337890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP2 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 2 q11EdgeS005G010082P07AtanP2 q11EdgeS005G010082P07AtanP3 q11EdgeS005G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f42a17e0203dc841 : q11EdgeS005G010082P07AtanP4 = N3.frac (766182710096771806705222191383819098611989511790863580563871360447515283355712890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP4_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP4 = N3.frac (766182710096771806705222191383819098611989511790863580563871360447515283355712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f42a17e0203dc841
  have hBridge2 : q11EdgeS005G010082P07AtanP3 = N3.frac (818934675532137492856805563197413517257655563463965996337890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d82aca93ae15b683
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (818934675532137492856805563197413517257655563463965996337890625 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (766182710096771806705222191383819098611989511790863580563871360447515283355712890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP3 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (766182710096771806705222191383819098611989511790863580563871360447515283355712890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (766182710096771806705222191383819098611989511790863580563871360447515283355712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (766182710096771806705222191383819098611989511790863580563871360447515283355712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP3 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 3 q11EdgeS005G010082P07AtanP3 q11EdgeS005G010082P07AtanP4 q11EdgeS005G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_04631c9a279b15e7 : q11EdgeS005G010082P07AtanP5 = N3.frac (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP5_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP5 = N3.frac (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_04631c9a279b15e7
  have hBridge2 : q11EdgeS005G010082P07AtanP4 = N3.frac (766182710096771806705222191383819098611989511790863580563871360447515283355712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f42a17e0203dc841
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (766182710096771806705222191383819098611989511790863580563871360447515283355712890625 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP4 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP4 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 4 q11EdgeS005G010082P07AtanP4 q11EdgeS005G010082P07AtanP5 q11EdgeS005G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27434eaa92134a94 : q11EdgeS005G010082P07AtanP6 = N3.frac (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanP6_exact : (q11EdgeS005G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P07AtanP6 = N3.frac (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_27434eaa92134a94
  have hBridge2 : q11EdgeS005G010082P07AtanP5 = N3.frac (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_04631c9a279b15e7
  have hBridge3 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30587328225 : Int) * (-30587328225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (935584647943881650625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P07AtanDown ^ 2) = (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanDown) := pow_two q11EdgeS005G010082P07AtanDown
  have hBridge10 : (q11EdgeS005G010082P07AtanDown ^ 2) = N3.frac (935584647943881650625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716828781086577387702334363379285397697495221070841747651353863934522916344824684542445106601715087890625 : Int) * (935584647943881650625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P07AtanP5 * (q11EdgeS005G010082P07AtanDown ^ 2)) = N3.frac (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P07AtanP5 * (q11EdgeS005G010082P07AtanDown ^ 2)) = q11EdgeS005G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P07AtanDown ^ 2) 5 q11EdgeS005G010082P07AtanP5 q11EdgeS005G010082P07AtanP6 q11EdgeS005G010082P07AtanP5_exact hBridge19
def q11EdgeS005G010082P07AtanSeries : QI := ⟨((-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725 : Rat) / (1001 * 2 ^ 494)), ((-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS005G010082P07AtanShifted : QI := ⟨((3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Rat) / (477313995361328125 * 2 ^ 494)), ((3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G010082P07AtanPositive : QI := ⟨((3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Rat) / (477313995361328125 * 2 ^ 494)), ((3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G010082P07AtanValue : QI := ⟨((-18438605989 : Rat) / 137438953472), ((-73754423955 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5041b335b58a0c88 : q11EdgeS005G010082P07AtanSeries.lo = N3.frac (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7098f048da744900 : q11EdgeS005G010082P07AtanSeries.hi = N3.frac (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanSeries_exact : atser q11EdgeS005G010082P07AtanRatio = q11EdgeS005G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P07AtanRatio q11EdgeS005G010082P07AtanDown q11EdgeS005G010082P07AtanUp q11EdgeS005G010082P07AtanH0 q11EdgeS005G010082P07AtanP6 q11EdgeS005G010082P07AtanSeries
    q11EdgeS005G010082P07AtanDown_exact q11EdgeS005G010082P07AtanUp_exact q11EdgeS005G010082P07AtanH0_exact q11EdgeS005G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07AtanDown = N3.frac (-30587328225) (274877906944) := by simp only [q11EdgeS005G010082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P07AtanUp = N3.frac (-122349312899) (1099511627776) := by simp only [q11EdgeS005G010082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P07AtanH0 = N3.frac (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8c8af0b6d80591e
  have hBridge7 : q11EdgeS005G010082P07AtanP6 = N3.frac (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_27434eaa92134a94
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-30587328225 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-30587328225 : Int) * (188845261986421358974927578348935434714288461485359754415768899741864975385999847785009332188116688400212726470677177 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (-5776272012114785600116659384563291720939000268782969840520516452151541775763123414000119678325982592697356824380748650915420825 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) = N3.frac (-5776272012114785600116659384563291720939000268782969840520516452151541775763123414000119678325982592697356824380748650915420825) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082P07AtanDown) = N3.frac (30587328225) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30587328225) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30587328225 : Int) * (670654002788927314819176082174458390989164133301421802161650372692586255908372479965971776499010990191405286848545074462890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) = N3.frac (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat)) = N3.frac (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-5776272012114785600116659384563291720939000268782969840520516452151541775763123414000119678325982592697356824380748650915420825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) - (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat))) = N3.frac (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-5776272012114785600116659384563291720939000268782969840520516452151541775763123414000119678325982592697356824380748650915420825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20513514108714985174042045349539730516790945763688241521889414457241712833593234570276415558861590544866769082836724056303501129150390625 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5673756055955785162107011417987558242290358423252244513490202636332011444255942608112110558392126538031708245283661241447095273301771870283865292715475 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) + (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat))) = N3.frac (-5673756055955785162107011417987558242290358423252244513490202636332011444255942608112110558392126538031708245283661241447095273301771870283865292715475) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-122349312899 : Int) * 274877906944 - (-30587328225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082P07AtanUp - q11EdgeS005G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-5673756055955785162107011417987558242290358423252244513490202636332011444255942608112110558392126538031708245283661241447095273301771870283865292715475 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) + (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P07AtanUp - q11EdgeS005G010082P07AtanDown)) = N3.frac (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082P07AtanSeries.lo = N3.frac (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5041b335b58a0c88
  have hBridge53 : q11EdgeS005G010082P07AtanSeries.hi = N3.frac (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7098f048da744900
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) - (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat))) = q11EdgeS005G010082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082P07AtanDown * q11EdgeS005G010082P07AtanH0) + (((-q11EdgeS005G010082P07AtanDown) * q11EdgeS005G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P07AtanUp - q11EdgeS005G010082P07AtanDown)) = q11EdgeS005G010082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f1d8663c71c7dc99 : q11EdgeS005G010082P07AtanShifted.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45f16d9d1f7d4311 : q11EdgeS005G010082P07AtanShifted.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanShifted_exact : atanS q11EdgeS005G010082P07AtanReduced = q11EdgeS005G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P07AtanReduced q11EdgeS005G010082P07AtanRatio q11EdgeS005G010082P07AtanIndex q11EdgeS005G010082P07AtanSeries q11EdgeS005G010082P07AtanShifted
    q11EdgeS005G010082P07AtanIndex_exact q11EdgeS005G010082P07AtanRatio_exact q11EdgeS005G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P07AtanSeries.lo = N3.frac (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5041b335b58a0c88
  have hBridge9 : q11EdgeS005G010082P07AtanSeries.hi = N3.frac (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7098f048da744900
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (-5673756055958944243279753525704360717274187541751830319137810625526382414082357831888483916515949106027772930227570723885852128806442609457754452871725 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G010082P07AtanSeries.lo) = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (-5673756055909220966073737658151406361861821300763412833359130292118138056135634132758413833832157434558781696219576551262911436878637909565129723393491 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G010082P07AtanSeries.hi) = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P07AtanShifted.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1d8663c71c7dc99
  have hBridge21 : q11EdgeS005G010082P07AtanShifted.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45f16d9d1f7d4311
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G010082P07AtanSeries.lo) = q11EdgeS005G010082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G010082P07AtanSeries.hi) = q11EdgeS005G010082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20a7a21f719a0b4b : q11EdgeS005G010082P07AtanPositive.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_882f0b3df7bb7c4b : q11EdgeS005G010082P07AtanPositive.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P07AtanPositive_exact : atanP q11EdgeS005G010082P07AtanMagnitude = q11EdgeS005G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P07AtanMagnitude q11EdgeS005G010082P07AtanReduced q11EdgeS005G010082P07AtanShifted q11EdgeS005G010082P07AtanPositive
    q11EdgeS005G010082P07AtanReduced_exact q11EdgeS005G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07AtanMagnitude = N3.frac (218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (218464322008837529293 : Int) * 1 ≤ (1 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P07AtanShifted.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1d8663c71c7dc99
  have hBridge10 : q11EdgeS005G010082P07AtanShifted.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45f16d9d1f7d4311
  have hBridge11 : q11EdgeS005G010082P07AtanPositive.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20a7a21f719a0b4b
  have hBridge12 : q11EdgeS005G010082P07AtanPositive.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_882f0b3df7bb7c4b
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P07AtanShifted.lo = q11EdgeS005G010082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P07AtanShifted.hi = q11EdgeS005G010082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P07AtanValue_exact : atanI q11EdgeS005G010082P07AtanArgument = q11EdgeS005G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P07AtanArgument q11EdgeS005G010082P07AtanMagnitude q11EdgeS005G010082P07AtanPositive q11EdgeS005G010082P07AtanValue
    q11EdgeS005G010082P07AtanMagnitude_exact q11EdgeS005G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07AtanArgument = N3.frac (-218464322008837529293) (1618623077018750000000) := by simp only [q11EdgeS005G010082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1618623077018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-218464322008837529293 : Int) * 1 < (0 : Int) * 1618623077018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P07AtanPositive.lo = N3.frac (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20a7a21f719a0b4b
  have hBridge10 : q11EdgeS005G010082P07AtanPositive.hi = N3.frac (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_882f0b3df7bb7c4b
  have hBridge11 : (-q11EdgeS005G010082P07AtanPositive.hi) = N3.frac (-3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-147508847912 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8327968245254917061879431044296064005078955323828050326098990568912443917867959527809634030853207787961606330753401523367341208422616068614353578628968956855259758592 rfl
  have hInt14 : (-3275218444252418705122303432806669699472014310939417033014556698164657638084840330418240582447837136697559674524862407473349401947721839445196507324806127076381954833 : Int) * 1099511627776 < ((-147508847912 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16085080964638115935096966041820806870345628588731606877104260341907846008370988798287447290760506767749227716531973707244716788881818100069993813371031043144740241407 rfl
  have hBridge15 : (rdn (-q11EdgeS005G010082P07AtanPositive.hi)) = N3.frac (-147508847912) 1099511627776 := root129_rdn_cert (-147508847912 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G010082P07AtanPositive.lo) = N3.frac (-3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-147508847910 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9984236648834394183996525835312260977806006089628528510489300681669168781797137888246802655488674017694302384075243342378843856041046615393387644694489287475620478975 rfl
  have hInt19 : (-3275218444228708798874014506917556491042813026915986293726723881367864187542033749284242060641799521212876863463211243399969472397708326660294980499587937144774978799 : Int) * 1099511627776 ≤ (-147508847910 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14428812561058638812979871250804609897618577822931128692713950229151121144441810437850278666125040538016531663210131888233214141263387553290959747305510712524379521024 rfl
  have hBridge20 : (rup (-q11EdgeS005G010082P07AtanPositive.lo)) = N3.frac (-147508847910) 1099511627776 := root129_rup_cert (-147508847910 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G010082P07AtanValue.lo = N3.frac (-18438605989) (137438953472) := by simp only [q11EdgeS005G010082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G010082P07AtanValue.hi = N3.frac (-73754423955) (549755813888) := by simp only [q11EdgeS005G010082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-147508847912 : Int) * 137438953472 = (-18438605989 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G010082P07AtanPositive.hi)) = q11EdgeS005G010082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-147508847910 : Int) * 549755813888 = (-73754423955 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G010082P07AtanPositive.lo)) = q11EdgeS005G010082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G010082P07 : EV := ⟨⟨((-5517721185 : Rat) / 274877906944), ((-11035442367 : Rat) / 549755813888)⟩, ⟨((150503493383 : Rat) / 1099511627776), ((37625873349 : Rat) / 274877906944)⟩, ⟨((-18438605989 : Rat) / 137438953472), ((-73754423955 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G010082P07AtU_exact : edge q11EdgeS005G010082P07U q11EdgeS005G010082Y = q11EdgeS005G010082P07 := by
  refine q11Edge082_exact q11EdgeS005G010082P07U q11EdgeS005G010082Y q11EdgeS005G010082P07LogArgument q11EdgeS005G010082P07AtanArgument q11EdgeS005G010082P07LogValue q11EdgeS005G010082P07AtanValue q11EdgeS005G010082P07
    q11EdgeS005G010082P07LogArgument_exact q11EdgeS005G010082P07AtanArgument_exact q11EdgeS005G010082P07LogValue_exact q11EdgeS005G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P07U = N3.frac (-218464322008837529293) (1424356431939176230625) := by simp only [q11EdgeS005G010082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1424356431939176230625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-218464322008837529293 : Int) * 1 < (0 : Int) * 1424356431939176230625 := by decide +kernel
  have hBridge19 : q11EdgeS005G010082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P07LogValue.lo = N3.frac (150503493383) (549755813888) := by simp only [q11EdgeS005G010082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P07LogValue.hi = N3.frac (37625873349) (137438953472) := by simp only [q11EdgeS005G010082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (150503493383 : Int) * (1099511627776 : Int) = (150503493383 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) = N3.frac (150503493383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (37625873349 : Int) * (274877906944 : Int) = (37625873349 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) = N3.frac (37625873349) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P07AtanValue.lo = N3.frac (-18438605989) (137438953472) := by simp only [q11EdgeS005G010082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P07AtanValue.hi = N3.frac (-73754423955) (549755813888) := by simp only [q11EdgeS005G010082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((37625873349 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-237252033595 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-237252033595) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (78304822950732950677951086592000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-218464322008837529293 : Int) * (-237252033595 : Int) * (78304822950732950677951086592000 : Int) = (10366220932909923877343926519667 : Int) * 1424356431939176230625 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (10366220932909923877343926519667) (78304822950732950677951086592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2447025717210404708685971456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (-18438605989 : Int) * (2447025717210404708685971456 : Int) = (-373064414523144150191171875 : Int) * 2278970291102681969 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.lo) = N3.frac (-373064414523144150191171875) (2447025717210404708685971456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (78304822950732950677951086592000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2447025717210404708685971456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (78304822950732950677951086592000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10366220932909923877343926519667 : Int) * 2447025717210404708685971456 + (-373064414523144150191171875 : Int) * 78304822950732950677951086592000) * (78304822950732950677951086592000 : Int) = (-1571840331830688928773573480333 : Int) * 78304822950732950677951086592000 * 2447025717210404708685971456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.lo)) = N3.frac (-1571840331830688928773573480333) (78304822950732950677951086592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((150503493383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-949008134393 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-949008134393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1424356431939176230625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-218464322008837529293 : Int) * (-949008134393 : Int) * (1566096459014659013559021731840000 : Int) = (207324418661038513732993418274149 : Int) * 1424356431939176230625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (207324418661038513732993418274149) (1566096459014659013559021731840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (-73754423955 : Int) * (9788102868841618834743885824 : Int) = (-1492257658072343812301953125 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.hi) = N3.frac (-1492257658072343812301953125) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1566096459014659013559021731840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((207324418661038513732993418274149 : Int) * 9788102868841618834743885824 + (-1492257658072343812301953125 : Int) * 1566096459014659013559021731840000) * (1566096459014659013559021731840000 : Int) = (-31436806630536496235319081725851 : Int) * 1566096459014659013559021731840000 * 9788102868841618834743885824 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.hi)) = N3.frac (-31436806630536496235319081725851) (1566096459014659013559021731840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (78304822950732950677951086592000 : Nat) := by decide +kernel
  have hInt79 : (-22070884740 : Int) * 78304822950732950677951086592000 ≤ (-1571840331830688928773573480333 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1571840331830688928773573480333 : Int) * 1099511627776 < ((-22070884740 : Int)+1) * 78304822950732950677951086592000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.lo))) = N3.frac (-22070884740) 1099511627776 := root129_rdn_cert (-22070884740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1566096459014659013559021731840000 : Nat) := by decide +kernel
  have hInt83 : ((-22070884734 : Int)-1) * 1566096459014659013559021731840000 < (-31436806630536496235319081725851 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-31436806630536496235319081725851 : Int) * 1099511627776 ≤ (-22070884734 : Int) * 1566096459014659013559021731840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.hi))) = N3.frac (-22070884734) 1099511627776 := root129_rup_cert (-22070884734 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P07.g.lo = N3.frac (-5517721185) (274877906944) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-22070884740 : Int) * 274877906944 = (-5517721185 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.lo))) = q11EdgeS005G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P07.g.hi = N3.frac (-11035442367) (549755813888) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-22070884734 : Int) * 549755813888 = (-11035442367 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P07AtanValue.hi))) = q11EdgeS005G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P07.l.lo = N3.frac (150503493383) (1099511627776) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (150503493383 : Int) * 1099511627776 = (150503493383 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.lo) = q11EdgeS005G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P07.l.hi = N3.frac (37625873349) (274877906944) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (37625873349 : Int) * 274877906944 = (37625873349 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P07LogValue.hi) = q11EdgeS005G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P07.a.lo = N3.frac (-18438605989) (137438953472) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-18438605989 : Int) * 137438953472 = (-18438605989 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P07AtanValue.lo = q11EdgeS005G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P07.a.hi = N3.frac (-73754423955) (549755813888) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-73754423955 : Int) * 549755813888 = (-73754423955 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P07AtanValue.hi = q11EdgeS005G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P07_exact : edge (q11EdgeS005G010082X - pinnedEdge 7) q11EdgeS005G010082Y = q11EdgeS005G010082P07 := by
  rw [q11EdgeS005G010082P07U_exact]
  exact q11EdgeS005G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
