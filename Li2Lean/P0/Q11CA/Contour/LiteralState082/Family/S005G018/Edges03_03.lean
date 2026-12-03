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

def q11EdgeS005G018082P03U : Rat := ((-625967790488979768129 : Rat) / 4929976509918704551250)
def q11EdgeS005G018082P03LogArgument : Rat := ((24514541694310503441372602593459490604160641 : Rat) / 24304668388350210794591791224987463876562500)
def q11EdgeS005G018082P03AtanArgument : Rat := ((-208655930162993256043 : Rat) / 1637162383162500000000)
theorem q11EdgeS005G018082P03U_exact : q11EdgeS005G018082X - pinnedEdge 3 = q11EdgeS005G018082P03U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (20 : Int) * 19719906039674818205000) * (4929976509918704551250 : Int) = (-625967790488979768129 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 3) = N3.frac (-625967790488979768129) (4929976509918704551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P03U = N3.frac (-625967790488979768129) (4929976509918704551250) := by simp only [q11EdgeS005G018082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-625967790488979768129 : Int) * 4929976509918704551250 = (-625967790488979768129 : Int) * 4929976509918704551250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 3) = q11EdgeS005G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P03LogArgument_exact : q11EdgeS005G018082P03U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P03LogArgument := by
  have hBridge1 : q11EdgeS005G018082P03U = N3.frac (-625967790488979768129) (4929976509918704551250) := by simp only [q11EdgeS005G018082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-625967790488979768129 : Int) * (-625967790488979768129 : Int) * (24304668388350210794591791224987463876562500 : Int) = (391835674729655269859946343459490604160641 : Int) * 4929976509918704551250 * 4929976509918704551250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03U * q11EdgeS005G018082P03U) = N3.frac (391835674729655269859946343459490604160641) (24304668388350210794591791224987463876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03U ^ 2) = (q11EdgeS005G018082P03U * q11EdgeS005G018082P03U) := pow_two q11EdgeS005G018082P03U
  have hBridge8 : (q11EdgeS005G018082P03U ^ 2) = N3.frac (391835674729655269859946343459490604160641) (24304668388350210794591791224987463876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((391835674729655269859946343459490604160641 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 24304668388350210794591791224987463876562500) * (24304668388350210794591791224987463876562500 : Int) = (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P03U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P03LogArgument = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := by simp only [q11EdgeS005G018082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 = (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P03U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P03AtanArgument_exact : q11EdgeS005G018082P03U / q11EdgeS005G018082Y = q11EdgeS005G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P03U = N3.frac (-625967790488979768129) (4929976509918704551250) := by simp only [q11EdgeS005G018082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-625967790488979768129 : Int) * 3943981207934963641 * (1637162383162500000000 : Int) = (-208655930162993256043 : Int) * 4929976509918704551250 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03U / q11EdgeS005G018082Y) = N3.frac (-208655930162993256043) (1637162383162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P03AtanArgument = N3.frac (-208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-208655930162993256043 : Int) * 1637162383162500000000 = (-208655930162993256043 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P03U / q11EdgeS005G018082Y) = q11EdgeS005G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P03LogK : Int := 0
def q11EdgeS005G018082P03LogDown : Rat := ((554503011763 : Rat) / 549755813888)
def q11EdgeS005G018082P03LogUp : Rat := ((1109006023527 : Rat) / 1099511627776)
def q11EdgeS005G018082P03LogY : Rat := ((4747197875 : Rat) / 1104258825651)
theorem q11EdgeS005G018082P03LogK_exact : logRed q11EdgeS005G018082P03LogArgument = q11EdgeS005G018082P03LogK := by
  have hBridge1 : q11EdgeS005G018082P03LogArgument = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := by simp only [q11EdgeS005G018082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (24304668388350210794591791224987463876562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2043486496351600795528340696896311196664961 : Int) * 24514541694310503441372602593459490604160641 + (-2061132211973875848851782482873291156683456 : Int) * 24304668388350210794591791224987463876562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P03LogArgument.num = (24514541694310503441372602593459490604160641 : Int) ∧ q11EdgeS005G018082P03LogArgument.den = (24304668388350210794591791224987463876562500 : Nat) := N3.canonical hInt2 (2043486496351600795528340696896311196664961) (-2061132211973875848851782482873291156683456) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24514541694310503441372602593459490604160641 := by decide +kernel
  have hInt6 : (24514541694310503441372602593459490604160641 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24514541694310503441372602593459490604160641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 24304668388350210794591791224987463876562500 := by decide +kernel
  have hInt9 : (24304668388350210794591791224987463876562500 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 24304668388350210794591791224987463876562500 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24514541694310503441372602593459490604160641 : Int) * 1 * (24304668388350210794591791224987463876562500 : Int) = (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P03LogArgument / pow2z (0 : Int)) = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24304668388350210794591791224987463876562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (24514541694310503441372602593459490604160641 : Int) * 3 ≤ (4 : Int) * 24304668388350210794591791224987463876562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (24304668388350210794591791224987463876562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 24304668388350210794591791224987463876562500 ≤ (24514541694310503441372602593459490604160641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24514541694310503441372602593459490604160641 : Int) - (Nat.log2 24304668388350210794591791224987463876562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P03LogDown_exact : rdn (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK) = q11EdgeS005G018082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogArgument = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := by simp only [q11EdgeS005G018082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24514541694310503441372602593459490604160641 : Int) * 1 * (24304668388350210794591791224987463876562500 : Int) = (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK) = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24304668388350210794591791224987463876562500 : Nat) := by decide +kernel
  have hInt17 : (1109006023526 : Int) * 24304668388350210794591791224987463876562500 ≤ (24514541694310503441372602593459490604160641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24514541694310503441372602593459490604160641 : Int) * 1099511627776 < ((1109006023526 : Int)+1) * 24304668388350210794591791224987463876562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK)) = N3.frac (1109006023526) 1099511627776 := root129_rdn_cert (1109006023526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P03LogDown = N3.frac (554503011763) (549755813888) := by simp only [q11EdgeS005G018082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1109006023526 : Int) * 549755813888 = (554503011763 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK)) = q11EdgeS005G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P03LogUp_exact : rup (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK) = q11EdgeS005G018082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogArgument = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := by simp only [q11EdgeS005G018082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24304668388350210794591791224987463876562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24514541694310503441372602593459490604160641 : Int) * 1 * (24304668388350210794591791224987463876562500 : Int) = (24514541694310503441372602593459490604160641 : Int) * 24304668388350210794591791224987463876562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK) = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24304668388350210794591791224987463876562500 : Nat) := by decide +kernel
  have hInt17 : ((1109006023527 : Int)-1) * 24304668388350210794591791224987463876562500 < (24514541694310503441372602593459490604160641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (24514541694310503441372602593459490604160641 : Int) * 1099511627776 ≤ (1109006023527 : Int) * 24304668388350210794591791224987463876562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK)) = N3.frac (1109006023527) 1099511627776 := root129_rup_cert (1109006023527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P03LogUp = N3.frac (1109006023527) (1099511627776) := by simp only [q11EdgeS005G018082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1109006023527 : Int) * 1099511627776 = (1109006023527 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P03LogArgument / pow2z q11EdgeS005G018082P03LogK)) = q11EdgeS005G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P03LogY_exact : logCoordinate q11EdgeS005G018082P03LogDown = q11EdgeS005G018082P03LogY := by
  have hBridge1 : q11EdgeS005G018082P03LogDown = N3.frac (554503011763) (549755813888) := by simp only [q11EdgeS005G018082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((554503011763 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (4747197875 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P03LogDown - (1 : Rat)) = N3.frac (4747197875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((554503011763 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1104258825651 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P03LogDown + (1 : Rat)) = N3.frac (1104258825651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4747197875 : Int) * 549755813888 * (1104258825651 : Int) = (4747197875 : Int) * 549755813888 * (1104258825651 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P03LogDown - (1 : Rat)) / (q11EdgeS005G018082P03LogDown + (1 : Rat))) = N3.frac (4747197875) (1104258825651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P03LogDown = ((q11EdgeS005G018082P03LogDown - (1 : Rat)) / (q11EdgeS005G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P03LogDown = N3.frac (4747197875) (1104258825651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4747197875 : Int) * 1104258825651 = (4747197875 : Int) * 1104258825651 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P03LogDown = q11EdgeS005G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P03LogH0 : Rat := ((3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404 : Rat) / 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779)
def q11EdgeS005G018082P03LogH1 : Rat := ((900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193 : Rat) / 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579)
def q11EdgeS005G018082P03LogH2 : Rat := ((2216058306011570941609098967967212968634721646947150634360764423084281504 : Rat) / 11080145259616367486575990922881727578381098705554044689876967795799141895)
def q11EdgeS005G018082P03LogH3 : Rat := ((1817355687351586662105950029955327244041680405679 : Rat) / 12721306948082168052363362564640257697366086027253)
def q11EdgeS005G018082P03LogH4 : Rat := ((165598344658004461875956 : Rat) / 1490362566034375752367979)
def q11EdgeS005G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P03LogP1 : Rat := ((22535887664404515625 : Rat) / 1219387554028125615573801)
def q11EdgeS005G018082P03LogP2 : Rat := ((507866232822659614262829132890869140625 : Rat) / 1486906006918694967159354065996913237354477587601)
def q11EdgeS005G018082P03LogP3 : Rat := ((11445216371435766527323343177680941765408776737213134765625 : Rat) / 1813114678846314679621525787380646331007816151817934585616231093858041401)
def q11EdgeS005G018082P03LogP4 : Rat := ((257928110441479901705241819701292777401587125798314588205757200717926025390625 : Rat) / 2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201)
def q11EdgeS005G018082P03LogP5 : Rat := ((5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625 : Rat) / 2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001)
def q11EdgeS005G018082P03LogP6 : Rat := ((130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625 : Rat) / 3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801)
theorem q11EdgeS005G018082P03LogH6_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 6 0 = q11EdgeS005G018082P03LogH6 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P03LogH5_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 5 1 = q11EdgeS005G018082P03LogH5 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1219387554028125615573801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH6)) = q11EdgeS005G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 5 0 q11EdgeS005G018082P03LogH6 q11EdgeS005G018082P03LogH5 q11EdgeS005G018082P03LogH6_exact hBridge32
theorem q11EdgeS005G018082P03LogH4_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 4 2 = q11EdgeS005G018082P03LogH4 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH4 = N3.frac (165598344658004461875956) (1490362566034375752367979) := by simp only [q11EdgeS005G018082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13413263094309381771311811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (1 : Int) * (13413263094309381771311811 : Int) = (22535887664404515625 : Int) * 1219387554028125615573801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH5) = N3.frac (22535887664404515625) (13413263094309381771311811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13413263094309381771311811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1490362566034375752367979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13413263094309381771311811 + (22535887664404515625 : Int) * 9) * (1490362566034375752367979 : Int) = (165598344658004461875956 : Int) * 9 * 13413263094309381771311811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH5)) = N3.frac (165598344658004461875956) (1490362566034375752367979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1490362566034375752367979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1490362566034375752367979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165598344658004461875956 : Int) * 1490362566034375752367979 = (165598344658004461875956 : Int) * 1490362566034375752367979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH5)) = q11EdgeS005G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 4 1 q11EdgeS005G018082P03LogH5 q11EdgeS005G018082P03LogH4 q11EdgeS005G018082P03LogH5_exact hBridge32
theorem q11EdgeS005G018082P03LogH3_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 3 3 = q11EdgeS005G018082P03LogH3 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH3 = N3.frac (1817355687351586662105950029955327244041680405679) (12721306948082168052363362564640257697366086027253) := by simp only [q11EdgeS005G018082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH4 = N3.frac (165598344658004461875956) (1490362566034375752367979) := by simp only [q11EdgeS005G018082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1490362566034375752367979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1817329564011738293194766080662893956766583718179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (165598344658004461875956 : Int) * (1817329564011738293194766080662893956766583718179 : Int) = (3731905692624130169135613204755325013812500 : Int) * 1219387554028125615573801 * 1490362566034375752367979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH4) = N3.frac (3731905692624130169135613204755325013812500) (1817329564011738293194766080662893956766583718179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1817329564011738293194766080662893956766583718179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12721306948082168052363362564640257697366086027253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1817329564011738293194766080662893956766583718179 + (3731905692624130169135613204755325013812500 : Int) * 7) * (12721306948082168052363362564640257697366086027253 : Int) = (1817355687351586662105950029955327244041680405679 : Int) * 7 * 1817329564011738293194766080662893956766583718179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH4)) = N3.frac (1817355687351586662105950029955327244041680405679) (12721306948082168052363362564640257697366086027253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12721306948082168052363362564640257697366086027253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12721306948082168052363362564640257697366086027253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1817355687351586662105950029955327244041680405679 : Int) * 12721306948082168052363362564640257697366086027253 = (1817355687351586662105950029955327244041680405679 : Int) * 12721306948082168052363362564640257697366086027253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH4)) = q11EdgeS005G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 3 2 q11EdgeS005G018082P03LogH4 q11EdgeS005G018082P03LogH3 q11EdgeS005G018082P03LogH4_exact hBridge32
theorem q11EdgeS005G018082P03LogH2_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 2 4 = q11EdgeS005G018082P03LogH2 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH2 = N3.frac (2216058306011570941609098967967212968634721646947150634360764423084281504) (11080145259616367486575990922881727578381098705554044689876967795799141895) := by simp only [q11EdgeS005G018082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH3 = N3.frac (1817355687351586662105950029955327244041680405679) (12721306948082168052363362564640257697366086027253) := by simp only [q11EdgeS005G018082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12721306948082168052363362564640257697366086027253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2216029051923273497315198184576345515676219741110808937975393559159828379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (1817355687351586662105950029955327244041680405679 : Int) * (2216029051923273497315198184576345515676219741110808937975393559159828379 : Int) = (5850817659488858780156678173490591700381167268339277074172784890625 : Int) * 1219387554028125615573801 * 12721306948082168052363362564640257697366086027253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH3) = N3.frac (5850817659488858780156678173490591700381167268339277074172784890625) (2216029051923273497315198184576345515676219741110808937975393559159828379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2216029051923273497315198184576345515676219741110808937975393559159828379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11080145259616367486575990922881727578381098705554044689876967795799141895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2216029051923273497315198184576345515676219741110808937975393559159828379 + (5850817659488858780156678173490591700381167268339277074172784890625 : Int) * 5) * (11080145259616367486575990922881727578381098705554044689876967795799141895 : Int) = (2216058306011570941609098967967212968634721646947150634360764423084281504 : Int) * 5 * 2216029051923273497315198184576345515676219741110808937975393559159828379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH3)) = N3.frac (2216058306011570941609098967967212968634721646947150634360764423084281504) (11080145259616367486575990922881727578381098705554044689876967795799141895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11080145259616367486575990922881727578381098705554044689876967795799141895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11080145259616367486575990922881727578381098705554044689876967795799141895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2216058306011570941609098967967212968634721646947150634360764423084281504 : Int) * 11080145259616367486575990922881727578381098705554044689876967795799141895 = (2216058306011570941609098967967212968634721646947150634360764423084281504 : Int) * 11080145259616367486575990922881727578381098705554044689876967795799141895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH3)) = q11EdgeS005G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 2 3 q11EdgeS005G018082P03LogH3 q11EdgeS005G018082P03LogH2 q11EdgeS005G018082P03LogH3_exact hBridge32
theorem q11EdgeS005G018082P03LogH1_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 1 5 = q11EdgeS005G018082P03LogH1 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH1 = N3.frac (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193) (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579) := by simp only [q11EdgeS005G018082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH2 = N3.frac (2216058306011570941609098967967212968634721646947150634360764423084281504) (11080145259616367486575990922881727578381098705554044689876967795799141895) := by simp only [q11EdgeS005G018082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11080145259616367486575990922881727578381098705554044689876967795799141895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (2216058306011570941609098967967212968634721646947150634360764423084281504 : Int) * (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) = (9988168208409465766992413923808857814206030923805087012911276293724545494875733843253300000 : Int) * 1219387554028125615573801 * 11080145259616367486575990922881727578381098705554044689876967795799141895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH2) = N3.frac (9988168208409465766992413923808857814206030923805087012911276293724545494875733843253300000) (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 + (9988168208409465766992413923808857814206030923805087012911276293724545494875733843253300000 : Int) * 3) * (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) = (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193 : Int) * 3 * 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH2)) = N3.frac (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193) (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193 : Int) * 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 = (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193 : Int) * 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH2)) = q11EdgeS005G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 1 4 q11EdgeS005G018082P03LogH2 q11EdgeS005G018082P03LogH1 q11EdgeS005G018082P03LogH2_exact hBridge32
theorem q11EdgeS005G018082P03LogH0_exact : hsum (q11EdgeS005G018082P03LogY ^ 2) 0 6 = q11EdgeS005G018082P03LogH0 := by
  have hBridge1 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge8 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P03LogH0 = N3.frac (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404) (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779) := by simp only [q11EdgeS005G018082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P03LogH1 = N3.frac (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193) (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579) := by simp only [q11EdgeS005G018082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22535887664404515625 : Int) * (900742736594870625058758248168459655004596043253790474478201482105772224634235816431608842866193 : Int) * (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) = (20299037126430310795995523742747624787581541397097775721343341704896585241738454615143620519302770752170696852765625 : Int) * 1219387554028125615573801 * 2702198245279986646778973767263607538440345511668600008173565712488435500266222822093296768698579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH1) = N3.frac (20299037126430310795995523742747624787581541397097775721343341704896585241738454615143620519302770752170696852765625) (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 + (20299037126430310795995523742747624787581541397097775721343341704896585241738454615143620519302770752170696852765625 : Int) * 1) * (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) = (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404 : Int) * 1 * 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH1)) = N3.frac (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404) (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404 : Int) * 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 = (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404 : Int) * 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P03LogY ^ 2) * q11EdgeS005G018082P03LogH1)) = q11EdgeS005G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 0 5 q11EdgeS005G018082P03LogH1 q11EdgeS005G018082P03LogH0 q11EdgeS005G018082P03LogH1_exact hBridge32
theorem q11EdgeS005G018082P03LogP0_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P03LogP0 := by
  have hBridge1 : q11EdgeS005G018082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P03LogP1_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P03LogP1 := by
  have hBridge1 : q11EdgeS005G018082P03LogP1 = N3.frac (22535887664404515625) (1219387554028125615573801) := by simp only [q11EdgeS005G018082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22535887664404515625 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP0 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22535887664404515625 : Int) * 1219387554028125615573801 = (22535887664404515625 : Int) * 1219387554028125615573801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP0 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 0 q11EdgeS005G018082P03LogP0 q11EdgeS005G018082P03LogP1 q11EdgeS005G018082P03LogP0_exact hBridge19
theorem q11EdgeS005G018082P03LogP2_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P03LogP2 := by
  have hBridge1 : q11EdgeS005G018082P03LogP2 = N3.frac (507866232822659614262829132890869140625) (1486906006918694967159354065996913237354477587601) := by simp only [q11EdgeS005G018082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP1 = N3.frac (22535887664404515625) (1219387554028125615573801) := by simp only [q11EdgeS005G018082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1486906006918694967159354065996913237354477587601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22535887664404515625 : Int) * (22535887664404515625 : Int) * (1486906006918694967159354065996913237354477587601 : Int) = (507866232822659614262829132890869140625 : Int) * 1219387554028125615573801 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP1 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (507866232822659614262829132890869140625) (1486906006918694967159354065996913237354477587601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1486906006918694967159354065996913237354477587601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1486906006918694967159354065996913237354477587601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (507866232822659614262829132890869140625 : Int) * 1486906006918694967159354065996913237354477587601 = (507866232822659614262829132890869140625 : Int) * 1486906006918694967159354065996913237354477587601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP1 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 1 q11EdgeS005G018082P03LogP1 q11EdgeS005G018082P03LogP2 q11EdgeS005G018082P03LogP1_exact hBridge19
theorem q11EdgeS005G018082P03LogP3_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P03LogP3 := by
  have hBridge1 : q11EdgeS005G018082P03LogP3 = N3.frac (11445216371435766527323343177680941765408776737213134765625) (1813114678846314679621525787380646331007816151817934585616231093858041401) := by simp only [q11EdgeS005G018082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP2 = N3.frac (507866232822659614262829132890869140625) (1486906006918694967159354065996913237354477587601) := by simp only [q11EdgeS005G018082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (1486906006918694967159354065996913237354477587601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1813114678846314679621525787380646331007816151817934585616231093858041401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (507866232822659614262829132890869140625 : Int) * (22535887664404515625 : Int) * (1813114678846314679621525787380646331007816151817934585616231093858041401 : Int) = (11445216371435766527323343177680941765408776737213134765625 : Int) * 1486906006918694967159354065996913237354477587601 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP2 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (11445216371435766527323343177680941765408776737213134765625) (1813114678846314679621525787380646331007816151817934585616231093858041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1813114678846314679621525787380646331007816151817934585616231093858041401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1813114678846314679621525787380646331007816151817934585616231093858041401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11445216371435766527323343177680941765408776737213134765625 : Int) * 1813114678846314679621525787380646331007816151817934585616231093858041401 = (11445216371435766527323343177680941765408776737213134765625 : Int) * 1813114678846314679621525787380646331007816151817934585616231093858041401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP2 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 2 q11EdgeS005G018082P03LogP2 q11EdgeS005G018082P03LogP3 q11EdgeS005G018082P03LogP2_exact hBridge19
theorem q11EdgeS005G018082P03LogP4_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P03LogP4 := by
  have hBridge1 : q11EdgeS005G018082P03LogP4 = N3.frac (257928110441479901705241819701292777401587125798314588205757200717926025390625) (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201) := by simp only [q11EdgeS005G018082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP3 = N3.frac (11445216371435766527323343177680941765408776737213134765625) (1813114678846314679621525787380646331007816151817934585616231093858041401) := by simp only [q11EdgeS005G018082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (1813114678846314679621525787380646331007816151817934585616231093858041401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11445216371435766527323343177680941765408776737213134765625 : Int) * (22535887664404515625 : Int) * (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 : Int) = (257928110441479901705241819701292777401587125798314588205757200717926025390625 : Int) * 1813114678846314679621525787380646331007816151817934585616231093858041401 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP3 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (257928110441479901705241819701292777401587125798314588205757200717926025390625) (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (257928110441479901705241819701292777401587125798314588205757200717926025390625 : Int) * 2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 = (257928110441479901705241819701292777401587125798314588205757200717926025390625 : Int) * 2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP3 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 3 q11EdgeS005G018082P03LogP3 q11EdgeS005G018082P03LogP4 q11EdgeS005G018082P03LogP3_exact hBridge19
theorem q11EdgeS005G018082P03LogP5_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P03LogP5 := by
  have hBridge1 : q11EdgeS005G018082P03LogP5 = N3.frac (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625) (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001) := by simp only [q11EdgeS005G018082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP4 = N3.frac (257928110441479901705241819701292777401587125798314588205757200717926025390625) (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201) := by simp only [q11EdgeS005G018082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (257928110441479901705241819701292777401587125798314588205757200717926025390625 : Int) * (22535887664404515625 : Int) * (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 : Int) = (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625 : Int) * 2210889473410898165546433082306587985996646327728854552142008310217810863854182308985424628935201 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP4 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625) (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625 : Int) * 2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 = (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625 : Int) * 2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP4 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 4 q11EdgeS005G018082P03LogP4 q11EdgeS005G018082P03LogP5 q11EdgeS005G018082P03LogP4_exact hBridge19
theorem q11EdgeS005G018082P03LogP6_exact : (q11EdgeS005G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P03LogP6 := by
  have hBridge1 : q11EdgeS005G018082P03LogP6 = N3.frac (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625) (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801) := by simp only [q11EdgeS005G018082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P03LogP5 = N3.frac (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625) (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001) := by simp only [q11EdgeS005G018082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge10 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge9.trans hBridge8
  have hInt11 : (2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5812638922401312461543395957106510527569331043458042772521622443032950561911799013614654541015625 : Int) * (22535887664404515625 : Int) * (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 : Int) = (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625 : Int) * 2695931107209045778434070358999523022115164072490739886415936221065857618443401603334679399181381128691448960781262269001 * 1219387554028125615573801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P03LogP5 * (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625) (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625 : Int) * 3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 = (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625 : Int) * 3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P03LogP5 * (q11EdgeS005G018082P03LogY ^ 2)) = q11EdgeS005G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03LogY ^ 2) 5 q11EdgeS005G018082P03LogP5 q11EdgeS005G018082P03LogP6 q11EdgeS005G018082P03LogP5_exact hBridge19
def q11EdgeS005G018082P03LogPositive : QI := ⟨((4726818837 : Rat) / 549755813888), ((2363409419 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082P03LogPositive_exact : logPos q11EdgeS005G018082P03LogArgument q11EdgeS005G018082P03LogK = q11EdgeS005G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P03LogArgument q11EdgeS005G018082P03LogK q11EdgeS005G018082P03LogDown q11EdgeS005G018082P03LogUp q11EdgeS005G018082P03LogY q11EdgeS005G018082P03LogH0 q11EdgeS005G018082P03LogP6 q11EdgeS005G018082P03LogPositive
    q11EdgeS005G018082P03LogDown_exact q11EdgeS005G018082P03LogUp_exact q11EdgeS005G018082P03LogY_exact q11EdgeS005G018082P03LogH0_exact q11EdgeS005G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03LogDown = N3.frac (554503011763) (549755813888) := by simp only [q11EdgeS005G018082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P03LogUp = N3.frac (1109006023527) (1099511627776) := by simp only [q11EdgeS005G018082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P03LogY = N3.frac (4747197875) (1104258825651) := by simp only [q11EdgeS005G018082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P03LogH0 = N3.frac (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404) (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779) := by simp only [q11EdgeS005G018082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P03LogP6 = N3.frac (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625) (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801) := by simp only [q11EdgeS005G018082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (554503011763 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1104258825651 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1104258825651 ≤ (4747197875 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4747197875 : Int) * (3295047207848182381730215323189826441321099225696745847839643391311086430238288142530334409286651793393634233873951094404 : Int) * (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) = (15642241103121574725162117005539182303858334436891737283279428447989782965568537213857700630804973659463199473573673653208593191500 : Int) * 1104258825651 * 3295026908811055951419419327666083693696311644155348750063922047969381533653046404075719265666132490622882063177098328779 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0) = N3.frac (15642241103121574725162117005539182303858334436891737283279428447989782965568537213857700630804973659463199473573673653208593191500) (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (15642241103121574725162117005539182303858334436891737283279428447989782965568537213857700630804973659463199473573673653208593191500 : Int) * (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) = (31284482206243149450324234011078364607716668873783474566558856895979565931137074427715401261609947318926398947147347306417186383000 : Int) * 1 * 3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) = N3.frac (31284482206243149450324234011078364607716668873783474566558856895979565931137074427715401261609947318926398947147347306417186383000) (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3630123721388314793735125384397719932144628345748571253705257610797516427818702733281102723169421932994125740603608065876983783922121815487195321453326688451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4747197875 : Int) * (130992977788981294026099784761625599012547232664627141696730721720615130242267480539111713893362320959568023681640625 : Int) * (3630123721388314793735125384397719932144628345748571253705257610797516427818702733281102723169421932994125740603608065876983783922121815487195321453326688451 : Int) = (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 1104258825651 * 3287384838647974820373560316653599907615078200431094897724376196295236783849568589134919136048190129181674383726422147516985400491197631830042801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) = N3.frac (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875) (3630123721388314793735125384397719932144628345748571253705257610797516427818702733281102723169421932994125740603608065876983783922121815487195321453326688451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1104258825651 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4747197875 : Int) * (4747197875 : Int) * (1219387554028125615573801 : Int) = (22535887664404515625 : Int) * 1104258825651 * 1104258825651 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) = N3.frac (22535887664404515625) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P03LogY ^ 2) = (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogY) := pow_two q11EdgeS005G018082P03LogY
  have hBridge38 : (q11EdgeS005G018082P03LogY ^ 2) = N3.frac (22535887664404515625) (1219387554028125615573801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1219387554028125615573801 - (22535887664404515625 : Int) * 1) * (1219387554028125615573801 : Int) = (1219365018140461211058176 : Int) * 1 * 1219387554028125615573801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2)) = N3.frac (1219365018140461211058176) (1219387554028125615573801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3630123721388314793735125384397719932144628345748571253705257610797516427818702733281102723169421932994125740603608065876983783922121815487195321453326688451 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1219387554028125615573801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3630056631921866778631358382570997865168882768249435352903497806026320200837944711942112493668606414657077818511247959492639937046554785230674615313237016576 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1219365018140461211058176 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 1219387554028125615573801 * (3630056631921866778631358382570997865168882768249435352903497806026320200837944711942112493668606414657077818511247959492639937046554785230674615313237016576 : Int) = (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 3630123721388314793735125384397719932144628345748571253705257610797516427818702733281102723169421932994125740603608065876983783922121815487195321453326688451 * (1219365018140461211058176 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))) = N3.frac (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875) (3630056631921866778631358382570997865168882768249435352903497806026320200837944711942112493668606414657077818511247959492639937046554785230674615313237016576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3630056631921866778631358382570997865168882768249435352903497806026320200837944711942112493668606414657077818511247959492639937046554785230674615313237016576 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * (1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 : Int) = (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 1 * 3630056631921866778631358382570997865168882768249435352903497806026320200837944711942112493668606414657077818511247959492639937046554785230674615313237016576 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2)))) = N3.frac (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875) (1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1109006023527 : Int) * 549755813888 - (554503011763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1109006023526 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (554503011763 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1109006023526 : Int) = (1 : Int) * 1099511627776 * (554503011763 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) / q11EdgeS005G018082P03LogDown) = N3.frac (1) (1109006023526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((31284482206243149450324234011078364607716668873783474566558856895979565931137074427715401261609947318926398947147347306417186383000 : Int) * 1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 - (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129) * (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) = (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375 : Int) * 3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 * 1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) = N3.frac (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375) (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375 : Int) * 1 + (0 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) * (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) = (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogK : Rat) * L2.lo)) = N3.frac (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375) (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((31284482206243149450324234011078364607716668873783474566558856895979565931137074427715401261609947318926398947147347306417186383000 : Int) * 1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 + (621849585799774197415451092758346425177966321242648554730043976599320489978940418796874982582177586664329282939434051513671875 : Int) * 3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129) * (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) = (171662414458187762549496766266083040324837838291760211763060143623707623974769324085364503443930992435701620347012517495092217530288152298935346782728726625 : Int) * 3638562544812141309559662493324881554263369487605102408555937271873876141556478358243262176387639548338199516593014590575253236710129 * 1815028315960933389315679191285498932584441384124717676451748903013160100418972355971056246834303207328538909255623979746319968523277392615337307656618508288 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) = N3.frac (171662414458187762549496766266083040324837838291760211763060143623707623974769324085364503443930992435701620347012517495092217530288152298935346782728726625) (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1109006023526 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((171662414458187762549496766266083040324837838291760211763060143623707623974769324085364503443930992435701620347012517495092217530288152298935346782728726625 : Int) * 1109006023526 + (1 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) * (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) = (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 * 1109006023526 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) / q11EdgeS005G018082P03LogDown)) = N3.frac (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593) (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593 : Int) * 1 + (0 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) * (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Int) = (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) / q11EdgeS005G018082P03LogDown)) + ((q11EdgeS005G018082P03LogK : Rat) * L2.hi)) = N3.frac (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593) (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Nat) := by decide +kernel
  have hInt113 : (9453637674 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 ≤ (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (171662414458187762549496766252402349437242805948620287722376522269792364907431055881303535958745941656164931133481267878284310623672908074267797649427945375 : Int) * 1099511627776 < ((9453637674 : Int)+1) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogK : Rat) * L2.lo))) = N3.frac (9453637674) 1099511627776 := root129_rdn_cert (9453637674 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 : Nat) := by decide +kernel
  have hInt117 : ((9453637676 : Int)-1) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 < (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (171662414476190650768347087225392386005049506926347525923732621046722949481832598067144685174526736120750997308131109833218305604162569234268896374084970593 : Int) * 1099511627776 ≤ (9453637676 : Int) * 19965311475570267282472471104140488258428855225371894440969237933144761104608695915681618715177335280613928001811863777209519653756051318768710384222803591168 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) / q11EdgeS005G018082P03LogDown)) + ((q11EdgeS005G018082P03LogK : Rat) * L2.hi))) = N3.frac (9453637676) 1099511627776 := root129_rup_cert (9453637676 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P03LogPositive.lo = N3.frac (4726818837) (549755813888) := by simp only [q11EdgeS005G018082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P03LogPositive.hi = N3.frac (2363409419) (274877906944) := by simp only [q11EdgeS005G018082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (9453637674 : Int) * 549755813888 = (4726818837 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogK : Rat) * L2.lo))) = q11EdgeS005G018082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (9453637676 : Int) * 274877906944 = (2363409419 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P03LogY * q11EdgeS005G018082P03LogP6) / ((1 : Rat) - (q11EdgeS005G018082P03LogY ^ 2))))) + ((q11EdgeS005G018082P03LogUp - q11EdgeS005G018082P03LogDown) / q11EdgeS005G018082P03LogDown)) + ((q11EdgeS005G018082P03LogK : Rat) * L2.hi))) = q11EdgeS005G018082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P03LogValue : QI := ⟨((4726818837 : Rat) / 549755813888), ((2363409419 : Rat) / 274877906944)⟩
theorem q11EdgeS005G018082P03LogValue_exact : logI q11EdgeS005G018082P03LogArgument = q11EdgeS005G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P03LogArgument q11EdgeS005G018082P03LogK q11EdgeS005G018082P03LogPositive q11EdgeS005G018082P03LogValue q11EdgeS005G018082P03LogK_exact q11EdgeS005G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03LogArgument = N3.frac (24514541694310503441372602593459490604160641) (24304668388350210794591791224987463876562500) := by simp only [q11EdgeS005G018082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (24304668388350210794591791224987463876562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 24304668388350210794591791224987463876562500 < (24514541694310503441372602593459490604160641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P03LogPositive.lo = N3.frac (4726818837) (549755813888) := by simp only [q11EdgeS005G018082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P03LogPositive.hi = N3.frac (2363409419) (274877906944) := by simp only [q11EdgeS005G018082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P03LogValue.lo = N3.frac (4726818837) (549755813888) := by simp only [q11EdgeS005G018082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P03LogValue.hi = N3.frac (2363409419) (274877906944) := by simp only [q11EdgeS005G018082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4726818837 : Int) * 549755813888 = (4726818837 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P03LogPositive.lo = q11EdgeS005G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2363409419 : Int) * 274877906944 = (2363409419 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P03LogPositive.hi = q11EdgeS005G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P03AtanMagnitude : Rat := ((208655930162993256043 : Rat) / 1637162383162500000000)
def q11EdgeS005G018082P03AtanReduced : Rat := ((208655930162993256043 : Rat) / 1637162383162500000000)
def q11EdgeS005G018082P03AtanRatio : Rat := ((-802538662510526975828 : Rat) / 6757305462812993256043)
def q11EdgeS005G018082P03AtanDown : Rat := ((-32646170727 : Rat) / 274877906944)
def q11EdgeS005G018082P03AtanUp : Rat := ((-130584682907 : Rat) / 1099511627776)
def q11EdgeS005G018082P03AtanIndex : Nat := 1
theorem q11EdgeS005G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P03AtanArgument = q11EdgeS005G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P03AtanArgument = N3.frac (-208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-208655930162993256043 : Int) * 1 < (0 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P03AtanArgument) = N3.frac (208655930162993256043) (1637162383162500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-208655930162993256043) (1637162383162500000000))
  have hBridge8 : q11EdgeS005G018082P03AtanMagnitude = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (208655930162993256043 : Int) * 1637162383162500000000 = (208655930162993256043 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P03AtanArgument) = q11EdgeS005G018082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P03AtanMagnitude = q11EdgeS005G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P03AtanMagnitude = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (208655930162993256043 : Int) * 1 ≤ (1 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P03AtanReduced = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (208655930162993256043 : Int) * 1637162383162500000000 = (208655930162993256043 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P03AtanMagnitude = q11EdgeS005G018082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P03AtanIndex_exact : atIdx q11EdgeS005G018082P03AtanReduced = q11EdgeS005G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P03AtanReduced = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1637162383162500000000 ≤ (208655930162993256043 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (208655930162993256043 : Int) * 8 < (3 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082P03AtanIndex]
theorem q11EdgeS005G018082P03AtanRatio_exact : (q11EdgeS005G018082P03AtanReduced - (q11EdgeS005G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P03AtanReduced * ((q11EdgeS005G018082P03AtanIndex : Rat) / 4)) = q11EdgeS005G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P03AtanReduced = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((208655930162993256043 : Int) * 4 - (1 : Int) * 1637162383162500000000) * (1637162383162500000000 : Int) = (-200634665627631743957 : Int) * 1637162383162500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P03AtanReduced - ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-200634665627631743957) (1637162383162500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (208655930162993256043 : Int) * (1 : Int) * (6548649532650000000000 : Int) = (208655930162993256043 : Int) * 1637162383162500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P03AtanReduced * ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (208655930162993256043) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6548649532650000000000 + (208655930162993256043 : Int) * 1) * (6548649532650000000000 : Int) = (6757305462812993256043 : Int) * 1 * 6548649532650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P03AtanReduced * ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6757305462812993256043) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1637162383162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6757305462812993256043 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6757305462812993256043 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-200634665627631743957 : Int) * 6548649532650000000000 * (6757305462812993256043 : Int) = (-802538662510526975828 : Int) * 1637162383162500000000 * (6757305462812993256043 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P03AtanReduced - ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P03AtanReduced * ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-802538662510526975828) (6757305462812993256043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P03AtanRatio = N3.frac (-802538662510526975828) (6757305462812993256043) := by simp only [q11EdgeS005G018082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6757305462812993256043 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6757305462812993256043 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-802538662510526975828 : Int) * 6757305462812993256043 = (-802538662510526975828 : Int) * 6757305462812993256043 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P03AtanReduced - ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P03AtanReduced * ((q11EdgeS005G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P03AtanDown_exact : rdn q11EdgeS005G018082P03AtanRatio = q11EdgeS005G018082P03AtanDown := by
  have hBridge1 : q11EdgeS005G018082P03AtanRatio = N3.frac (-802538662510526975828) (6757305462812993256043) := by simp only [q11EdgeS005G018082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6757305462812993256043 : Nat) := by decide +kernel
  have hInt3 : (-130584682908 : Int) * 6757305462812993256043 ≤ (-802538662510526975828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-802538662510526975828 : Int) * 1099511627776 < ((-130584682908 : Int)+1) * 6757305462812993256043 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P03AtanRatio) = N3.frac (-130584682908) 1099511627776 := root129_rdn_cert (-130584682908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-130584682908 : Int) * 274877906944 = (-32646170727 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P03AtanRatio) = q11EdgeS005G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P03AtanUp_exact : rup q11EdgeS005G018082P03AtanRatio = q11EdgeS005G018082P03AtanUp := by
  have hBridge1 : q11EdgeS005G018082P03AtanRatio = N3.frac (-802538662510526975828) (6757305462812993256043) := by simp only [q11EdgeS005G018082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6757305462812993256043 : Nat) := by decide +kernel
  have hInt3 : ((-130584682907 : Int)-1) * 6757305462812993256043 < (-802538662510526975828 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-802538662510526975828 : Int) * 1099511627776 ≤ (-130584682907 : Int) * 6757305462812993256043 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P03AtanRatio) = N3.frac (-130584682907) 1099511627776 := root129_rup_cert (-130584682907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P03AtanUp = N3.frac (-130584682907) (1099511627776) := by simp only [q11EdgeS005G018082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-130584682907 : Int) * 1099511627776 = (-130584682907 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P03AtanRatio) = q11EdgeS005G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P03AtanH0 : Rat := ((943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G018082P03AtanH1 : Rat := ((12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G018082P03AtanH2 : Rat := ((32883636599286331709779307773601394810506266770787970266430231514433517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G018082P03AtanH3 : Rat := ((62117892156664262860521185004440079804711164711 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G018082P03AtanH4 : Rat := ((821544548816829672233735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P03AtanP1 : Rat := ((1065772463136431708529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G018082P03AtanP2 : Rat := ((1135870943179896685079114484946142011343841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G018082P03AtanP3 : Rat := ((1210579972917940355588783179431073244493293367605087726911319889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G018082P03AtanP4 : Rat := ((1290202799560388083679138416543921353434936552312398113065734960215856951526728633281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G018082P03AtanP5 : Rat := ((1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G018082P03AtanP6 : Rat := ((1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G018082P03AtanH6_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 6 0 = q11EdgeS005G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P03AtanH5_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 5 1 = q11EdgeS005G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1065772463136431708529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH6)) = q11EdgeS005G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 5 0 q11EdgeS005G018082P03AtanH6 q11EdgeS005G018082P03AtanH5 q11EdgeS005G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3778beebcab3f3d3 : q11EdgeS005G018082P03AtanH4 = N3.frac (821544548816829672233735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanH4_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 4 2 = q11EdgeS005G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH4 = N3.frac (821544548816829672233735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3778beebcab3f3d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1065772463136431708529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1065772463136431708529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH5) = N3.frac (-1065772463136431708529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1065772463136431708529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821544548816829672233735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH5)) = N3.frac (821544548816829672233735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821544548816829672233735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821544548816829672233735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH5)) = q11EdgeS005G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 4 1 q11EdgeS005G018082P03AtanH5 q11EdgeS005G018082P03AtanH4 q11EdgeS005G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99e76355f57361d0 : q11EdgeS005G018082P03AtanH3 = N3.frac (62117892156664262860521185004440079804711164711) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanH3_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 3 3 = q11EdgeS005G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH3 = N3.frac (62117892156664262860521185004440079804711164711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_99e76355f57361d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH4 = N3.frac (821544548816829672233735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3778beebcab3f3d3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1065772463136431708529 : Int) * (821544548816829672233735 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-97286617485424558006199664476815170875669535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH4) = N3.frac (-97286617485424558006199664476815170875669535) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-97286617485424558006199664476815170875669535 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62117892156664262860521185004440079804711164711 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH4)) = N3.frac (62117892156664262860521185004440079804711164711) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62117892156664262860521185004440079804711164711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62117892156664262860521185004440079804711164711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH4)) = q11EdgeS005G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 3 2 q11EdgeS005G018082P03AtanH4 q11EdgeS005G018082P03AtanH3 q11EdgeS005G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a10ab715f0aab70 : q11EdgeS005G018082P03AtanH2 = N3.frac (32883636599286331709779307773601394810506266770787970266430231514433517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanH2_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 2 4 = q11EdgeS005G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH2 = N3.frac (32883636599286331709779307773601394810506266770787970266430231514433517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a10ab715f0aab70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH3 = N3.frac (62117892156664262860521185004440079804711164711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_99e76355f57361d0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1065772463136431708529 : Int) * (62117892156664262860521185004440079804711164711 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-66203538928651303450090962721358035882939031556403006057883262520119 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH3) = N3.frac (-66203538928651303450090962721358035882939031556403006057883262520119) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-66203538928651303450090962721358035882939031556403006057883262520119 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32883636599286331709779307773601394810506266770787970266430231514433517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH3)) = N3.frac (32883636599286331709779307773601394810506266770787970266430231514433517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32883636599286331709779307773601394810506266770787970266430231514433517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32883636599286331709779307773601394810506266770787970266430231514433517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH3)) = q11EdgeS005G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 2 3 q11EdgeS005G018082P03AtanH3 q11EdgeS005G018082P03AtanH2 q11EdgeS005G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65bc59bdbd652e8f : q11EdgeS005G018082P03AtanH1 = N3.frac (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanH1_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 1 5 = q11EdgeS005G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH1 = N3.frac (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65bc59bdbd652e8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH2 = N3.frac (32883636599286331709779307773601394810506266770787970266430231514433517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a10ab715f0aab70
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1065772463136431708529 : Int) * (32883636599286331709779307773601394810506266770787970266430231514433517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-35046474375304708512453883609548425664512051630652595696624176469847157282133554847892366493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH2) = N3.frac (-35046474375304708512453883609548425664512051630652595696624176469847157282133554847892366493) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-35046474375304708512453883609548425664512051630652595696624176469847157282133554847892366493 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH2)) = N3.frac (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH2)) = q11EdgeS005G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 1 4 q11EdgeS005G018082P03AtanH2 q11EdgeS005G018082P03AtanH1 q11EdgeS005G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e4798f05d849992 : q11EdgeS005G018082P03AtanH0 = N3.frac (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanH0_exact : hsum (-q11EdgeS005G018082P03AtanDown ^ 2) 0 6 = q11EdgeS005G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge8 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (-1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P03AtanH0 = N3.frac (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e4798f05d849992
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P03AtanH1 = N3.frac (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65bc59bdbd652e8f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1065772463136431708529 : Int) * (12443002191094520165876263789773124195083509150090209516828752638613447334695753445546050736681 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4420469698004941157050076715741386645948295949598676774705410542576441657072476007589151272177420027552302640284083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH1) = N3.frac (-4420469698004941157050076715741386645948295949598676774705410542576441657072476007589151272177420027552302640284083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4420469698004941157050076715741386645948295949598676774705410542576441657072476007589151272177420027552302640284083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH1)) = N3.frac (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P03AtanDown ^ 2)) * q11EdgeS005G018082P03AtanH1)) = q11EdgeS005G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P03AtanDown ^ 2) 0 5 q11EdgeS005G018082P03AtanH1 q11EdgeS005G018082P03AtanH0 q11EdgeS005G018082P03AtanH1_exact hBridge33
theorem q11EdgeS005G018082P03AtanP0_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a4fcf400dd814c9a : q11EdgeS005G018082P03AtanP1 = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP1_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP1 = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a4fcf400dd814c9a
  have hBridge2 : q11EdgeS005G018082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP0 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1065772463136431708529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1065772463136431708529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP0 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 0 q11EdgeS005G018082P03AtanP0 q11EdgeS005G018082P03AtanP1 q11EdgeS005G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69fcc33e11863f82 : q11EdgeS005G018082P03AtanP2 = N3.frac (1135870943179896685079114484946142011343841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP2_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP2 = N3.frac (1135870943179896685079114484946142011343841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_69fcc33e11863f82
  have hBridge2 : q11EdgeS005G018082P03AtanP1 = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a4fcf400dd814c9a
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1065772463136431708529 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1135870943179896685079114484946142011343841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP1 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1135870943179896685079114484946142011343841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1135870943179896685079114484946142011343841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1135870943179896685079114484946142011343841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP1 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 1 q11EdgeS005G018082P03AtanP1 q11EdgeS005G018082P03AtanP2 q11EdgeS005G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2eb28f41706a7e9 : q11EdgeS005G018082P03AtanP3 = N3.frac (1210579972917940355588783179431073244493293367605087726911319889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP3_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP3 = N3.frac (1210579972917940355588783179431073244493293367605087726911319889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2eb28f41706a7e9
  have hBridge2 : q11EdgeS005G018082P03AtanP2 = N3.frac (1135870943179896685079114484946142011343841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_69fcc33e11863f82
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1135870943179896685079114484946142011343841 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1210579972917940355588783179431073244493293367605087726911319889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP2 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1210579972917940355588783179431073244493293367605087726911319889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1210579972917940355588783179431073244493293367605087726911319889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1210579972917940355588783179431073244493293367605087726911319889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP2 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 2 q11EdgeS005G018082P03AtanP2 q11EdgeS005G018082P03AtanP3 q11EdgeS005G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d012d06424730564 : q11EdgeS005G018082P03AtanP4 = N3.frac (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP4_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP4 = N3.frac (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d012d06424730564
  have hBridge2 : q11EdgeS005G018082P03AtanP3 = N3.frac (1210579972917940355588783179431073244493293367605087726911319889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2eb28f41706a7e9
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1210579972917940355588783179431073244493293367605087726911319889 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP3 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP3 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 3 q11EdgeS005G018082P03AtanP3 q11EdgeS005G018082P03AtanP4 q11EdgeS005G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1faa439b507f1aed : q11EdgeS005G018082P03AtanP5 = N3.frac (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP5_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP5 = N3.frac (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1faa439b507f1aed
  have hBridge2 : q11EdgeS005G018082P03AtanP4 = N3.frac (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d012d06424730564
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1290202799560388083679138416543921353434936552312398113065734960215856951526728633281 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP4 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP4 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 4 q11EdgeS005G018082P03AtanP4 q11EdgeS005G018082P03AtanP5 q11EdgeS005G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_103f6c0b94e94d7d : q11EdgeS005G018082P03AtanP6 = N3.frac (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanP6_exact : (q11EdgeS005G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P03AtanP6 = N3.frac (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_103f6c0b94e94d7d
  have hBridge2 : q11EdgeS005G018082P03AtanP5 = N3.frac (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1faa439b507f1aed
  have hBridge3 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32646170727 : Int) * (-32646170727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065772463136431708529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P03AtanDown ^ 2) = (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanDown) := pow_two q11EdgeS005G018082P03AtanDown
  have hBridge10 : (q11EdgeS005G018082P03AtanDown ^ 2) = N3.frac (1065772463136431708529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1375062615632994697471488128284572082932412709225247339069314089769254813593648392359168263551671920953649 : Int) * (1065772463136431708529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P03AtanP5 * (q11EdgeS005G018082P03AtanDown ^ 2)) = N3.frac (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P03AtanP5 * (q11EdgeS005G018082P03AtanDown ^ 2)) = q11EdgeS005G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P03AtanDown ^ 2) 5 q11EdgeS005G018082P03AtanP5 q11EdgeS005G018082P03AtanP6 q11EdgeS005G018082P03AtanP5_exact hBridge19
def q11EdgeS005G018082P03AtanSeries : QI := ⟨((-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767 : Rat) / (5005 * 2 ^ 494)), ((-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G018082P03AtanShifted : QI := ⟨((3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Rat) / (477313995361328125 * 2 ^ 494)), ((3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G018082P03AtanPositive : QI := ⟨((3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Rat) / (477313995361328125 * 2 ^ 494)), ((3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G018082P03AtanValue : QI := ⟨((-17422630439 : Rat) / 137438953472), ((-69690521755 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6ab1525e1a9b5ae0 : q11EdgeS005G018082P03AtanSeries.lo = N3.frac (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_587fbc94eb0655f6 : q11EdgeS005G018082P03AtanSeries.hi = N3.frac (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanSeries_exact : atser q11EdgeS005G018082P03AtanRatio = q11EdgeS005G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P03AtanRatio q11EdgeS005G018082P03AtanDown q11EdgeS005G018082P03AtanUp q11EdgeS005G018082P03AtanH0 q11EdgeS005G018082P03AtanP6 q11EdgeS005G018082P03AtanSeries
    q11EdgeS005G018082P03AtanDown_exact q11EdgeS005G018082P03AtanUp_exact q11EdgeS005G018082P03AtanH0_exact q11EdgeS005G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03AtanDown = N3.frac (-32646170727) (274877906944) := by simp only [q11EdgeS005G018082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P03AtanUp = N3.frac (-130584682907) (1099511627776) := by simp only [q11EdgeS005G018082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P03AtanH0 = N3.frac (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e4798f05d849992
  have hBridge7 : q11EdgeS005G018082P03AtanP6 = N3.frac (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_103f6c0b94e94d7d
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-32646170727 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-32646170727 : Int) * (943690304402737214888414325693964320538782930245976133672800399497086238469579154329566630485990862579357183376473677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-30807874790946358883363660330917741961755660165603468964649615398175682280120116268083313442767780681527690194422205974563453179 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) = N3.frac (-30807874790946358883363660330917741961755660165603468964649615398175682280120116268083313442767780681527690194422205974563453179) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082P03AtanDown) = N3.frac (32646170727) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32646170727) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32646170727 : Int) * (1465503870830001204775292866157940955333922254829620024695853179545819298381660441874360005388953986176460561417668768086972321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) = N3.frac (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat)) = N3.frac (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30807874790946358883363660330917741961755660165603468964649615398175682280120116268083313442767780681527690194422205974563453179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) - (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat))) = N3.frac (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30807874790946358883363660330917741961755660165603468964649615398175682280120116268083313442767780681527690194422205974563453179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (47843089568195574524709898580017300974616707225712575622758779148378601134059041591172616619788431872663929436623483757303067575889447367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30261103666793211136737228852444999912599660569707865692731713648981527146792779509987514033654911106795512953435166269173721185903483278281216834997177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) + (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat))) = N3.frac (-30261103666793211136737228852444999912599660569707865692731713648981527146792779509987514033654911106795512953435166269173721185903483278281216834997177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-130584682907 : Int) * 274877906944 - (-32646170727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082P03AtanUp - q11EdgeS005G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-30261103666793211136737228852444999912599660569707865692731713648981527146792779509987514033654911106795512953435166269173721185903483278281216834997177 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) + (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P03AtanUp - q11EdgeS005G018082P03AtanDown)) = N3.frac (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082P03AtanSeries.lo = N3.frac (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ab1525e1a9b5ae0
  have hBridge53 : q11EdgeS005G018082P03AtanSeries.hi = N3.frac (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_587fbc94eb0655f6
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) - (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat))) = q11EdgeS005G018082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082P03AtanDown * q11EdgeS005G018082P03AtanH0) + (((-q11EdgeS005G018082P03AtanDown) * q11EdgeS005G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P03AtanUp - q11EdgeS005G018082P03AtanDown)) = q11EdgeS005G018082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f8534b8737a25678 : q11EdgeS005G018082P03AtanShifted.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36e41b86e581eed0 : q11EdgeS005G018082P03AtanShifted.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanShifted_exact : atanS q11EdgeS005G018082P03AtanReduced = q11EdgeS005G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P03AtanReduced q11EdgeS005G018082P03AtanRatio q11EdgeS005G018082P03AtanIndex q11EdgeS005G018082P03AtanSeries q11EdgeS005G018082P03AtanShifted
    q11EdgeS005G018082P03AtanIndex_exact q11EdgeS005G018082P03AtanRatio_exact q11EdgeS005G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P03AtanSeries.lo = N3.frac (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ab1525e1a9b5ae0
  have hBridge9 : q11EdgeS005G018082P03AtanSeries.hi = N3.frac (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_587fbc94eb0655f6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-30261103666830050315704739444829026534506273891458320557295512332211051406737031032860739495680114021592750045977117494839921268396606640314651709469767 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082P03AtanSeries.lo) = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-30261103666560390156570860053264240510456974957263707292076351927912160206191237133219030410855065589430880208114742818252802003787813474687538988387257 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082P03AtanSeries.hi) = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P03AtanShifted.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8534b8737a25678
  have hBridge21 : q11EdgeS005G018082P03AtanShifted.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36e41b86e581eed0
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082P03AtanSeries.lo) = q11EdgeS005G018082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082P03AtanSeries.hi) = q11EdgeS005G018082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ac655985d40f9142 : q11EdgeS005G018082P03AtanPositive.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a160a77065158ed : q11EdgeS005G018082P03AtanPositive.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P03AtanPositive_exact : atanP q11EdgeS005G018082P03AtanMagnitude = q11EdgeS005G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P03AtanMagnitude q11EdgeS005G018082P03AtanReduced q11EdgeS005G018082P03AtanShifted q11EdgeS005G018082P03AtanPositive
    q11EdgeS005G018082P03AtanReduced_exact q11EdgeS005G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03AtanMagnitude = N3.frac (208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (208655930162993256043 : Int) * 1 ≤ (1 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P03AtanShifted.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8534b8737a25678
  have hBridge10 : q11EdgeS005G018082P03AtanShifted.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36e41b86e581eed0
  have hBridge11 : q11EdgeS005G018082P03AtanPositive.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac655985d40f9142
  have hBridge12 : q11EdgeS005G018082P03AtanPositive.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a160a77065158ed
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P03AtanShifted.lo = q11EdgeS005G018082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P03AtanShifted.hi = q11EdgeS005G018082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P03AtanValue_exact : atanI q11EdgeS005G018082P03AtanArgument = q11EdgeS005G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P03AtanArgument q11EdgeS005G018082P03AtanMagnitude q11EdgeS005G018082P03AtanPositive q11EdgeS005G018082P03AtanValue
    q11EdgeS005G018082P03AtanMagnitude_exact q11EdgeS005G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03AtanArgument = N3.frac (-208655930162993256043) (1637162383162500000000) := by simp only [q11EdgeS005G018082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1637162383162500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-208655930162993256043 : Int) * 1 < (0 : Int) * 1637162383162500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P03AtanPositive.lo = N3.frac (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ac655985d40f9142
  have hBridge10 : q11EdgeS005G018082P03AtanPositive.hi = N3.frac (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a160a77065158ed
  have hBridge11 : (-q11EdgeS005G018082P03AtanPositive.hi) = N3.frac (-3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-139381043512 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8931976143861815933467436130271010156534084418574550801037595358630762886227998231921838264955572253608831106429401813974890905992990934977258973828968956855259758592 rfl
  have hInt14 : (-3094752422999377883455378788097348801306514771235414354593469388582760863267081153264943039714236671243746910641571157059622135693809492904565177652965268616909298583 : Int) * 1099511627776 < ((-139381043512 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15481073066031217063508960955845860718890499493985106402165655552189527040010950094175243056658142302102002940855973416637167091311443233707088418171031043144740241407 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P03AtanPositive.hi)) = N3.frac (-139381043512) 1099511627776 := root129_rdn_cert (-139381043512 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P03AtanPositive.lo) = N3.frac (-3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-139381043510 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12794844090050317576924904826200303296130788319486908353297701482566251391721467615190237518713045098396017271316431144184513300368522175253346223894489287475620478975 rfl
  have hInt19 : (-3094752422973661086614152387595044536913085073701420161981723117991710304912139314029351627034662938699650793551324658602047278454265639337117695771428795604247635049 : Int) * 1099511627776 ≤ (-139381043510 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11618205119842715420051492259916567579293795593072748849905549428254038534517480710906843802900669457314816775968944086427544696935911993431001168105510712524379521024 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P03AtanPositive.lo)) = N3.frac (-139381043510) 1099511627776 := root129_rup_cert (-139381043510 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P03AtanValue.lo = N3.frac (-17422630439) (137438953472) := by simp only [q11EdgeS005G018082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P03AtanValue.hi = N3.frac (-69690521755) (549755813888) := by simp only [q11EdgeS005G018082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-139381043512 : Int) * 137438953472 = (-17422630439 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P03AtanPositive.hi)) = q11EdgeS005G018082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-139381043510 : Int) * 549755813888 = (-69690521755 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P03AtanPositive.lo)) = q11EdgeS005G018082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P03 : EV := ⟨⟨((18555459 : Rat) / 137438953472), ((37110919 : Rat) / 274877906944)⟩, ⟨((4726818837 : Rat) / 1099511627776), ((2363409419 : Rat) / 549755813888)⟩, ⟨((-17422630439 : Rat) / 137438953472), ((-69690521755 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082P03AtU_exact : edge q11EdgeS005G018082P03U q11EdgeS005G018082Y = q11EdgeS005G018082P03 := by
  refine q11Edge082_exact q11EdgeS005G018082P03U q11EdgeS005G018082Y q11EdgeS005G018082P03LogArgument q11EdgeS005G018082P03AtanArgument q11EdgeS005G018082P03LogValue q11EdgeS005G018082P03AtanValue q11EdgeS005G018082P03
    q11EdgeS005G018082P03LogArgument_exact q11EdgeS005G018082P03AtanArgument_exact q11EdgeS005G018082P03LogValue_exact q11EdgeS005G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P03U = N3.frac (-625967790488979768129) (4929976509918704551250) := by simp only [q11EdgeS005G018082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4929976509918704551250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-625967790488979768129 : Int) * 1 < (0 : Int) * 4929976509918704551250 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P03LogValue.lo = N3.frac (4726818837) (549755813888) := by simp only [q11EdgeS005G018082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P03LogValue.hi = N3.frac (2363409419) (274877906944) := by simp only [q11EdgeS005G018082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (4726818837 : Int) * (1099511627776 : Int) = (4726818837 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) = N3.frac (4726818837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2363409419 : Int) * (549755813888 : Int) = (2363409419 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) = N3.frac (2363409419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P03AtanValue.lo = N3.frac (-17422630439) (137438953472) := by simp only [q11EdgeS005G018082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P03AtanValue.hi = N3.frac (-69690521755) (549755813888) := by simp only [q11EdgeS005G018082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2363409419 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-547392404469 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-547392404469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2710283248659079125287053557760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-625967790488979768129 : Int) * (-547392404469 : Int) * (2710283248659079125287053557760000 : Int) = (342650013955909864522827403368501 : Int) * 4929976509918704551250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (342650013955909864522827403368501) (2710283248659079125287053557760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-17422630439 : Int) * (4234817576029811133261021184 : Int) = (-534818909446364129687578125 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.lo) = N3.frac (-534818909446364129687578125) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2710283248659079125287053557760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2710283248659079125287053557760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((342650013955909864522827403368501 : Int) * 4234817576029811133261021184 + (-534818909446364129687578125 : Int) * 2710283248659079125287053557760000) * (2710283248659079125287053557760000 : Int) = (365911910236821522777403368501 : Int) * 2710283248659079125287053557760000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.lo)) = N3.frac (365911910236821522777403368501) (2710283248659079125287053557760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((4726818837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1094784808939 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1094784808939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4929976509918704551250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-625967790488979768129 : Int) * (-1094784808939 : Int) * (5420566497318158250574107115520000 : Int) = (685300027912445696836143786505131 : Int) * 4929976509918704551250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (685300027912445696836143786505131) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-69690521755 : Int) * (16939270304119244533044084736 : Int) = (-2139275637754759724066015625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.hi) = N3.frac (-2139275637754759724066015625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5420566497318158250574107115520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((685300027912445696836143786505131 : Int) * 16939270304119244533044084736 + (-2139275637754759724066015625 : Int) * 5420566497318158250574107115520000) * (5420566497318158250574107115520000 : Int) = (731823830922585135018786505131 : Int) * 5420566497318158250574107115520000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.hi)) = N3.frac (731823830922585135018786505131) (5420566497318158250574107115520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2710283248659079125287053557760000 : Nat) := by decide +kernel
  have hInt79 : (148443672 : Int) * 2710283248659079125287053557760000 ≤ (365911910236821522777403368501 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (365911910236821522777403368501 : Int) * 1099511627776 < ((148443672 : Int)+1) * 2710283248659079125287053557760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.lo))) = N3.frac (148443672) 1099511627776 := root129_rdn_cert (148443672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5420566497318158250574107115520000 : Nat) := by decide +kernel
  have hInt83 : ((148443676 : Int)-1) * 5420566497318158250574107115520000 < (731823830922585135018786505131 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (731823830922585135018786505131 : Int) * 1099511627776 ≤ (148443676 : Int) * 5420566497318158250574107115520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.hi))) = N3.frac (148443676) 1099511627776 := root129_rup_cert (148443676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P03.g.lo = N3.frac (18555459) (137438953472) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (148443672 : Int) * 137438953472 = (18555459 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.lo))) = q11EdgeS005G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P03.g.hi = N3.frac (37110919) (274877906944) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (148443676 : Int) * 274877906944 = (37110919 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P03AtanValue.hi))) = q11EdgeS005G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P03.l.lo = N3.frac (4726818837) (1099511627776) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4726818837 : Int) * 1099511627776 = (4726818837 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.lo) = q11EdgeS005G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P03.l.hi = N3.frac (2363409419) (549755813888) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2363409419 : Int) * 549755813888 = (2363409419 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P03LogValue.hi) = q11EdgeS005G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P03.a.lo = N3.frac (-17422630439) (137438953472) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-17422630439 : Int) * 137438953472 = (-17422630439 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P03AtanValue.lo = q11EdgeS005G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P03.a.hi = N3.frac (-69690521755) (549755813888) := by simp only [q11EdgeS005G018082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-69690521755 : Int) * 549755813888 = (-69690521755 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P03AtanValue.hi = q11EdgeS005G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P03_exact : edge (q11EdgeS005G018082X - pinnedEdge 3) q11EdgeS005G018082Y = q11EdgeS005G018082P03 := by
  rw [q11EdgeS005G018082P03U_exact]
  exact q11EdgeS005G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
