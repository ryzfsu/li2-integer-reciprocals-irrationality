/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082P03U : Rat := ((-4786418920737933823761 : Rat) / 10296915532427675211250)
def q11EdgeS005G025082P03LogArgument : Rat := ((82213468264303051701204894494490530608185121 : Rat) / 106026469481950314074925918356317732126562500)
def q11EdgeS005G025082P03AtanArgument : Rat := ((-4786418920737933823761 : Rat) / 7700887103412500000000)
theorem q11EdgeS005G025082P03U_exact : q11EdgeS005G025082X - pinnedEdge 3 = q11EdgeS005G025082P03U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (20 : Int) * 41187662129710700845000) * (10296915532427675211250 : Int) = (-4786418920737933823761 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 3) = N3.frac (-4786418920737933823761) (10296915532427675211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P03U = N3.frac (-4786418920737933823761) (10296915532427675211250) := by simp only [q11EdgeS005G025082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4786418920737933823761 : Int) * 10296915532427675211250 = (-4786418920737933823761 : Int) * 10296915532427675211250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 3) = q11EdgeS005G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P03LogArgument_exact : q11EdgeS005G025082P03U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P03LogArgument := by
  have hBridge1 : q11EdgeS005G025082P03U = N3.frac (-4786418920737933823761) (10296915532427675211250) := by simp only [q11EdgeS005G025082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4786418920737933823761 : Int) * (-4786418920737933823761 : Int) * (106026469481950314074925918356317732126562500 : Int) = (22909806084798087232059738244490530608185121 : Int) * 10296915532427675211250 * 10296915532427675211250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03U * q11EdgeS005G025082P03U) = N3.frac (22909806084798087232059738244490530608185121) (106026469481950314074925918356317732126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03U ^ 2) = (q11EdgeS005G025082P03U * q11EdgeS005G025082P03U) := pow_two q11EdgeS005G025082P03U
  have hBridge8 : (q11EdgeS005G025082P03U ^ 2) = N3.frac (22909806084798087232059738244490530608185121) (106026469481950314074925918356317732126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((22909806084798087232059738244490530608185121 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 106026469481950314074925918356317732126562500) * (106026469481950314074925918356317732126562500 : Int) = (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P03U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P03LogArgument = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := by simp only [q11EdgeS005G025082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 = (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P03U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P03AtanArgument_exact : q11EdgeS005G025082P03U / q11EdgeS005G025082Y = q11EdgeS005G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P03U = N3.frac (-4786418920737933823761) (10296915532427675211250) := by simp only [q11EdgeS005G025082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4786418920737933823761 : Int) * 8237532425942140169 * (7700887103412500000000 : Int) = (-4786418920737933823761 : Int) * 10296915532427675211250 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03U / q11EdgeS005G025082Y) = N3.frac (-4786418920737933823761) (7700887103412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P03AtanArgument = N3.frac (-4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4786418920737933823761 : Int) * 7700887103412500000000 = (-4786418920737933823761 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P03U / q11EdgeS005G025082Y) = q11EdgeS005G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P03LogK : Int := 0
def q11EdgeS005G025082P03LogDown : Rat := ((852566955761 : Rat) / 1099511627776)
def q11EdgeS005G025082P03LogUp : Rat := ((426283477881 : Rat) / 549755813888)
def q11EdgeS005G025082P03LogY : Rat := ((-246944672015 : Rat) / 1952078583537)
theorem q11EdgeS005G025082P03LogK_exact : logRed q11EdgeS005G025082P03LogArgument = q11EdgeS005G025082P03LogK := by
  have hBridge1 : q11EdgeS005G025082P03LogArgument = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := by simp only [q11EdgeS005G025082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (106026469481950314074925918356317732126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (36353393709660293580987569479048393724723781 : Int) * 82213468264303051701204894494490530608185121 + (-28188607945279798781068311740102372283127241 : Int) * 106026469481950314074925918356317732126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P03LogArgument.num = (82213468264303051701204894494490530608185121 : Int) ∧ q11EdgeS005G025082P03LogArgument.den = (106026469481950314074925918356317732126562500 : Nat) := N3.canonical hInt2 (36353393709660293580987569479048393724723781) (-28188607945279798781068311740102372283127241) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 82213468264303051701204894494490530608185121 := by decide +kernel
  have hInt6 : (82213468264303051701204894494490530608185121 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 82213468264303051701204894494490530608185121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 106026469481950314074925918356317732126562500 := by decide +kernel
  have hInt9 : (106026469481950314074925918356317732126562500 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 106026469481950314074925918356317732126562500 = 146 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53013234740975157037462959178158866063281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82213468264303051701204894494490530608185121 : Int) * 2 * (53013234740975157037462959178158866063281250 : Int) = (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P03LogArgument / pow2z (-1 : Int)) = N3.frac (82213468264303051701204894494490530608185121) (53013234740975157037462959178158866063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (53013234740975157037462959178158866063281250 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 53013234740975157037462959178158866063281250 < (82213468264303051701204894494490530608185121 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G025082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (145 : Int) - 146 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 82213468264303051701204894494490530608185121 : Int) - (Nat.log2 106026469481950314074925918356317732126562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G025082P03LogArgument (-1) he hBridge43
theorem q11EdgeS005G025082P03LogDown_exact : rdn (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK) = q11EdgeS005G025082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogArgument = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := by simp only [q11EdgeS005G025082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82213468264303051701204894494490530608185121 : Int) * 1 * (106026469481950314074925918356317732126562500 : Int) = (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK) = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106026469481950314074925918356317732126562500 : Nat) := by decide +kernel
  have hInt17 : (852566955761 : Int) * 106026469481950314074925918356317732126562500 ≤ (82213468264303051701204894494490530608185121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (82213468264303051701204894494490530608185121 : Int) * 1099511627776 < ((852566955761 : Int)+1) * 106026469481950314074925918356317732126562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK)) = N3.frac (852566955761) 1099511627776 := root129_rdn_cert (852566955761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P03LogDown = N3.frac (852566955761) (1099511627776) := by simp only [q11EdgeS005G025082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (852566955761 : Int) * 1099511627776 = (852566955761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK)) = q11EdgeS005G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P03LogUp_exact : rup (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK) = q11EdgeS005G025082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogArgument = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := by simp only [q11EdgeS005G025082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (106026469481950314074925918356317732126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82213468264303051701204894494490530608185121 : Int) * 1 * (106026469481950314074925918356317732126562500 : Int) = (82213468264303051701204894494490530608185121 : Int) * 106026469481950314074925918356317732126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK) = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106026469481950314074925918356317732126562500 : Nat) := by decide +kernel
  have hInt17 : ((852566955762 : Int)-1) * 106026469481950314074925918356317732126562500 < (82213468264303051701204894494490530608185121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (82213468264303051701204894494490530608185121 : Int) * 1099511627776 ≤ (852566955762 : Int) * 106026469481950314074925918356317732126562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK)) = N3.frac (852566955762) 1099511627776 := root129_rup_cert (852566955762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P03LogUp = N3.frac (426283477881) (549755813888) := by simp only [q11EdgeS005G025082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (852566955762 : Int) * 549755813888 = (426283477881 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P03LogArgument / pow2z q11EdgeS005G025082P03LogK)) = q11EdgeS005G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P03LogY_exact : logCoordinate q11EdgeS005G025082P03LogDown = q11EdgeS005G025082P03LogY := by
  have hBridge1 : q11EdgeS005G025082P03LogDown = N3.frac (852566955761) (1099511627776) := by simp only [q11EdgeS005G025082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((852566955761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-246944672015 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P03LogDown - (1 : Rat)) = N3.frac (-246944672015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((852566955761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1952078583537 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P03LogDown + (1 : Rat)) = N3.frac (1952078583537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-246944672015 : Int) * 1099511627776 * (1952078583537 : Int) = (-246944672015 : Int) * 1099511627776 * (1952078583537 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P03LogDown - (1 : Rat)) / (q11EdgeS005G025082P03LogDown + (1 : Rat))) = N3.frac (-246944672015) (1952078583537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P03LogDown = ((q11EdgeS005G025082P03LogDown - (1 : Rat)) / (q11EdgeS005G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P03LogDown = N3.frac (-246944672015) (1952078583537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-246944672015 : Int) * 1952078583537 = (-246944672015 : Int) * 1952078583537 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P03LogDown = q11EdgeS005G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P03LogH0 : Rat := ((62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148 : Rat) / 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373)
def q11EdgeS005G025082P03LogH1 : Rat := ((5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199 : Rat) / 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917)
def q11EdgeS005G025082P03LogH2 : Rat := ((4309953343670840999329749569539158119839366674984701029971752725083723702368 : Rat) / 21303183595971166932644642564669587629948086407315221344970746554428289362465)
def q11EdgeS005G025082P03LogH3 : Rat := ((161742450274975379346562168512932842295719839172471 : Rat) / 1118098107349857122007309651351392442724030807664397)
def q11EdgeS005G025082P03LogH4 : Rat := ((4718394866519042942130676 : Rat) / 41916718759342023161734059)
def q11EdgeS005G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P03LogP1 : Rat := ((60981671036595924160225 : Rat) / 3810610796303820287430369)
def q11EdgeS005G025082P03LogP2 : Rat := ((3718764202415602215498846137090939871472050625 : Rat) / 14520754640907235350744281186381720035377023476161)
def q11EdgeS005G025082P03LogP3 : Rat := ((226776455254377272293782725436367852621867115849451148703261811390625 : Rat) / 55332944405119914110765305362778149688176847811208367129794146894618933409)
def q11EdgeS005G025082P03LogP4 : Rat := ((13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625 : Rat) / 210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921)
def q11EdgeS005G025082P03LogP5 : Rat := ((843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625 : Rat) / 803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849)
def q11EdgeS005G025082P03LogP6 : Rat := ((51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625 : Rat) / 3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281)
theorem q11EdgeS005G025082P03LogH6_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 6 0 = q11EdgeS005G025082P03LogH6 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P03LogH5_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 5 1 = q11EdgeS005G025082P03LogH5 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3810610796303820287430369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH6)) = q11EdgeS005G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 5 0 q11EdgeS005G025082P03LogH6 q11EdgeS005G025082P03LogH5 q11EdgeS005G025082P03LogH6_exact hBridge32
theorem q11EdgeS005G025082P03LogH4_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 4 2 = q11EdgeS005G025082P03LogH4 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH4 = N3.frac (4718394866519042942130676) (41916718759342023161734059) := by simp only [q11EdgeS005G025082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (1 : Int) * (41916718759342023161734059 : Int) = (60981671036595924160225 : Int) * 3810610796303820287430369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH5) = N3.frac (60981671036595924160225) (41916718759342023161734059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41916718759342023161734059 + (60981671036595924160225 : Int) * 9) * (41916718759342023161734059 : Int) = (4718394866519042942130676 : Int) * 9 * 41916718759342023161734059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH5)) = N3.frac (4718394866519042942130676) (41916718759342023161734059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4718394866519042942130676 : Int) * 41916718759342023161734059 = (4718394866519042942130676 : Int) * 41916718759342023161734059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH5)) = q11EdgeS005G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 4 1 q11EdgeS005G025082P03LogH5 q11EdgeS005G025082P03LogH4 q11EdgeS005G025082P03LogH5_exact hBridge32
theorem q11EdgeS005G025082P03LogH3_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 3 3 = q11EdgeS005G025082P03LogH3 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH3 = N3.frac (161742450274975379346562168512932842295719839172471) (1118098107349857122007309651351392442724030807664397) := by simp only [q11EdgeS005G025082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH4 = N3.frac (4718394866519042942130676) (41916718759342023161734059) := by simp only [q11EdgeS005G025082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41916718759342023161734059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (159728301049979588858187093050198920389147258237771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (4718394866519042942130676 : Int) * (159728301049979588858187093050198920389147258237771 : Int) = (287735603570827212625010780390560272367511562100 : Int) * 3810610796303820287430369 * 41916718759342023161734059 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH4) = N3.frac (287735603570827212625010780390560272367511562100) (159728301049979588858187093050198920389147258237771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159728301049979588858187093050198920389147258237771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1118098107349857122007309651351392442724030807664397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 159728301049979588858187093050198920389147258237771 + (287735603570827212625010780390560272367511562100 : Int) * 7) * (1118098107349857122007309651351392442724030807664397 : Int) = (161742450274975379346562168512932842295719839172471 : Int) * 7 * 159728301049979588858187093050198920389147258237771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH4)) = N3.frac (161742450274975379346562168512932842295719839172471) (1118098107349857122007309651351392442724030807664397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118098107349857122007309651351392442724030807664397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1118098107349857122007309651351392442724030807664397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (161742450274975379346562168512932842295719839172471 : Int) * 1118098107349857122007309651351392442724030807664397 = (161742450274975379346562168512932842295719839172471 : Int) * 1118098107349857122007309651351392442724030807664397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH4)) = q11EdgeS005G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 3 2 q11EdgeS005G025082P03LogH4 q11EdgeS005G025082P03LogH3 q11EdgeS005G025082P03LogH4_exact hBridge32
theorem q11EdgeS005G025082P03LogH2_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 2 4 = q11EdgeS005G025082P03LogH2 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH2 = N3.frac (4309953343670840999329749569539158119839366674984701029971752725083723702368) (21303183595971166932644642564669587629948086407315221344970746554428289362465) := by simp only [q11EdgeS005G025082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH3 = N3.frac (161742450274975379346562168512932842295719839172471) (1118098107349857122007309651351392442724030807664397) := by simp only [q11EdgeS005G025082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1118098107349857122007309651351392442724030807664397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4260636719194233386528928512933917525989617281463044268994149310885657872493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (161742450274975379346562168512932842295719839172471 : Int) * (4260636719194233386528928512933917525989617281463044268994149310885657872493 : Int) = (9863324895321522560164211321048118769949878704331352195520682839613165975 : Int) * 3810610796303820287430369 * 1118098107349857122007309651351392442724030807664397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH3) = N3.frac (9863324895321522560164211321048118769949878704331352195520682839613165975) (4260636719194233386528928512933917525989617281463044268994149310885657872493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4260636719194233386528928512933917525989617281463044268994149310885657872493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21303183595971166932644642564669587629948086407315221344970746554428289362465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4260636719194233386528928512933917525989617281463044268994149310885657872493 + (9863324895321522560164211321048118769949878704331352195520682839613165975 : Int) * 5) * (21303183595971166932644642564669587629948086407315221344970746554428289362465 : Int) = (4309953343670840999329749569539158119839366674984701029971752725083723702368 : Int) * 5 * 4260636719194233386528928512933917525989617281463044268994149310885657872493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH3)) = N3.frac (4309953343670840999329749569539158119839366674984701029971752725083723702368) (21303183595971166932644642564669587629948086407315221344970746554428289362465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21303183595971166932644642564669587629948086407315221344970746554428289362465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21303183595971166932644642564669587629948086407315221344970746554428289362465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4309953343670840999329749569539158119839366674984701029971752725083723702368 : Int) * 21303183595971166932644642564669587629948086407315221344970746554428289362465 = (4309953343670840999329749569539158119839366674984701029971752725083723702368 : Int) * 21303183595971166932644642564669587629948086407315221344970746554428289362465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH3)) = q11EdgeS005G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 2 3 q11EdgeS005G025082P03LogH3 q11EdgeS005G025082P03LogH2 q11EdgeS005G025082P03LogH3_exact hBridge32
theorem q11EdgeS005G025082P03LogH1_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 1 5 = q11EdgeS005G025082P03LogH1 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH1 = N3.frac (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199) (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917) := by simp only [q11EdgeS005G025082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH2 = N3.frac (4309953343670840999329749569539158119839366674984701029971752725083723702368) (21303183595971166932644642564669587629948086407315221344970746554428289362465) := by simp only [q11EdgeS005G025082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21303183595971166932644642564669587629948086407315221344970746554428289362465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (4309953343670840999329749569539158119839366674984701029971752725083723702368 : Int) * (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) = (52565631397362376762704852295848925476903940355863386608046781905880158734777644710679515648782560 : Int) * 3810610796303820287430369 * 21303183595971166932644642564669587629948086407315221344970746554428289362465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH2) = N3.frac (52565631397362376762704852295848925476903940355863386608046781905880158734777644710679515648782560) (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 + (52565631397362376762704852295848925476903940355863386608046781905880158734777644710679515648782560 : Int) * 3) * (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) = (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199 : Int) * 3 * 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH2)) = N3.frac (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199) (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199 : Int) * 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 = (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199 : Int) * 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH2)) = q11EdgeS005G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 1 4 q11EdgeS005G025082P03LogH2 q11EdgeS005G025082P03LogH1 q11EdgeS005G025082P03LogH2_exact hBridge32
theorem q11EdgeS005G025082P03LogH0_exact : hsum (q11EdgeS005G025082P03LogY ^ 2) 0 6 = q11EdgeS005G025082P03LogH0 := by
  have hBridge1 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge8 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P03LogH0 = N3.frac (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148) (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373) := by simp only [q11EdgeS005G025082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P03LogH1 = N3.frac (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199) (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917) := by simp only [q11EdgeS005G025082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (60981671036595924160225 : Int) * (5464441725160707055533622291676287519489830829227396653165353753373321743548475337447073635121429199 : Int) * (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) = (333230787682398954739880382633715912818700833822833822499351642436880320887203126868499394454890962178976455925315869409775 : Int) * 3810610796303820287430369 * 16235628281290034036312752318141315782038780666614599799671920914402324754441093078209182358417939917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH1) = N3.frac (333230787682398954739880382633715912818700833822833822499351642436880320887203126868499394454890962178976455925315869409775) (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 + (333230787682398954739880382633715912818700833822833822499351642436880320887203126868499394454890962178976455925315869409775 : Int) * 1) * (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) = (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148 : Int) * 1 * 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH1)) = N3.frac (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148) (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148 : Int) * 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 = (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148 : Int) * 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P03LogY ^ 2) * q11EdgeS005G025082P03LogH1)) = q11EdgeS005G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 0 5 q11EdgeS005G025082P03LogH1 q11EdgeS005G025082P03LogH0 q11EdgeS005G025082P03LogH1_exact hBridge32
theorem q11EdgeS005G025082P03LogP0_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P03LogP0 := by
  have hBridge1 : q11EdgeS005G025082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P03LogP1_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P03LogP1 := by
  have hBridge1 : q11EdgeS005G025082P03LogP1 = N3.frac (60981671036595924160225) (3810610796303820287430369) := by simp only [q11EdgeS005G025082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (60981671036595924160225 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP0 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60981671036595924160225 : Int) * 3810610796303820287430369 = (60981671036595924160225 : Int) * 3810610796303820287430369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP0 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 0 q11EdgeS005G025082P03LogP0 q11EdgeS005G025082P03LogP1 q11EdgeS005G025082P03LogP0_exact hBridge19
theorem q11EdgeS005G025082P03LogP2_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P03LogP2 := by
  have hBridge1 : q11EdgeS005G025082P03LogP2 = N3.frac (3718764202415602215498846137090939871472050625) (14520754640907235350744281186381720035377023476161) := by simp only [q11EdgeS005G025082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP1 = N3.frac (60981671036595924160225) (3810610796303820287430369) := by simp only [q11EdgeS005G025082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14520754640907235350744281186381720035377023476161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60981671036595924160225 : Int) * (60981671036595924160225 : Int) * (14520754640907235350744281186381720035377023476161 : Int) = (3718764202415602215498846137090939871472050625 : Int) * 3810610796303820287430369 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP1 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (3718764202415602215498846137090939871472050625) (14520754640907235350744281186381720035377023476161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14520754640907235350744281186381720035377023476161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14520754640907235350744281186381720035377023476161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3718764202415602215498846137090939871472050625 : Int) * 14520754640907235350744281186381720035377023476161 = (3718764202415602215498846137090939871472050625 : Int) * 14520754640907235350744281186381720035377023476161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP1 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 1 q11EdgeS005G025082P03LogP1 q11EdgeS005G025082P03LogP2 q11EdgeS005G025082P03LogP1_exact hBridge19
theorem q11EdgeS005G025082P03LogP3_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P03LogP3 := by
  have hBridge1 : q11EdgeS005G025082P03LogP3 = N3.frac (226776455254377272293782725436367852621867115849451148703261811390625) (55332944405119914110765305362778149688176847811208367129794146894618933409) := by simp only [q11EdgeS005G025082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP2 = N3.frac (3718764202415602215498846137090939871472050625) (14520754640907235350744281186381720035377023476161) := by simp only [q11EdgeS005G025082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (14520754640907235350744281186381720035377023476161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55332944405119914110765305362778149688176847811208367129794146894618933409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3718764202415602215498846137090939871472050625 : Int) * (60981671036595924160225 : Int) * (55332944405119914110765305362778149688176847811208367129794146894618933409 : Int) = (226776455254377272293782725436367852621867115849451148703261811390625 : Int) * 14520754640907235350744281186381720035377023476161 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP2 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (226776455254377272293782725436367852621867115849451148703261811390625) (55332944405119914110765305362778149688176847811208367129794146894618933409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55332944405119914110765305362778149688176847811208367129794146894618933409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55332944405119914110765305362778149688176847811208367129794146894618933409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (226776455254377272293782725436367852621867115849451148703261811390625 : Int) * 55332944405119914110765305362778149688176847811208367129794146894618933409 = (226776455254377272293782725436367852621867115849451148703261811390625 : Int) * 55332944405119914110765305362778149688176847811208367129794146894618933409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP2 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 2 q11EdgeS005G025082P03LogP2 q11EdgeS005G025082P03LogP3 q11EdgeS005G025082P03LogP2_exact hBridge19
theorem q11EdgeS005G025082P03LogP4_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P03LogP4 := by
  have hBridge1 : q11EdgeS005G025082P03LogP4 = N3.frac (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625) (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921) := by simp only [q11EdgeS005G025082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP3 = N3.frac (226776455254377272293782725436367852621867115849451148703261811390625) (55332944405119914110765305362778149688176847811208367129794146894618933409) := by simp only [q11EdgeS005G025082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (55332944405119914110765305362778149688176847811208367129794146894618933409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (226776455254377272293782725436367852621867115849451148703261811390625 : Int) * (60981671036595924160225 : Int) * (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 : Int) = (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625 : Int) * 55332944405119914110765305362778149688176847811208367129794146894618933409 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP3 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625) (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625 : Int) * 210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 = (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625 : Int) * 210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP3 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 3 q11EdgeS005G025082P03LogP3 q11EdgeS005G025082P03LogP4 q11EdgeS005G025082P03LogP3_exact hBridge19
theorem q11EdgeS005G025082P03LogP5_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P03LogP5 := by
  have hBridge1 : q11EdgeS005G025082P03LogP5 = N3.frac (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625) (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849) := by simp only [q11EdgeS005G025082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP4 = N3.frac (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625) (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921) := by simp only [q11EdgeS005G025082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13829207193167750086710722375367092569416709818085204376858756725722724337108770542562890625 : Int) * (60981671036595924160225 : Int) * (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 : Int) = (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625 : Int) * 210852315341429013458607172962874230935568580085903893502232739148082139668066143872846524135297921 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP4 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625) (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625 : Int) * 803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 = (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625 : Int) * 803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP4 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 4 q11EdgeS005G025082P03LogP4 q11EdgeS005G025082P03LogP5 q11EdgeS005G025082P03LogP4_exact hBridge19
theorem q11EdgeS005G025082P03LogP6_exact : (q11EdgeS005G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P03LogP6 := by
  have hBridge1 : q11EdgeS005G025082P03LogP6 = N3.frac (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625) (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281) := by simp only [q11EdgeS005G025082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P03LogP5 = N3.frac (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625) (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849) := by simp only [q11EdgeS005G025082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge10 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge9.trans hBridge8
  have hInt11 : (803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (843328163750681801235219768016536306971973544393472827044853011619752703900492097733768146325057445714951650390625 : Int) * (60981671036595924160225 : Int) * (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 : Int) = (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625 : Int) * 803476109265707035805389558375664208596281211282343928401433845723589802805341557171905119054278303181106842934307357962849 * 3810610796303820287430369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P03LogP5 * (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625) (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625 : Int) * 3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 = (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625 : Int) * 3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P03LogP5 * (q11EdgeS005G025082P03LogY ^ 2)) = q11EdgeS005G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03LogY ^ 2) 5 q11EdgeS005G025082P03LogP5 q11EdgeS005G025082P03LogP6 q11EdgeS005G025082P03LogP5_exact hBridge19
def q11EdgeS005G025082P03LogPositive : QI := ⟨((-69920593931 : Rat) / 274877906944), ((-8740074241 : Rat) / 34359738368)⟩
theorem q11EdgeS005G025082P03LogPositive_exact : logPos q11EdgeS005G025082P03LogArgument q11EdgeS005G025082P03LogK = q11EdgeS005G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P03LogArgument q11EdgeS005G025082P03LogK q11EdgeS005G025082P03LogDown q11EdgeS005G025082P03LogUp q11EdgeS005G025082P03LogY q11EdgeS005G025082P03LogH0 q11EdgeS005G025082P03LogP6 q11EdgeS005G025082P03LogPositive
    q11EdgeS005G025082P03LogDown_exact q11EdgeS005G025082P03LogUp_exact q11EdgeS005G025082P03LogY_exact q11EdgeS005G025082P03LogH0_exact q11EdgeS005G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03LogDown = N3.frac (852566955761) (1099511627776) := by simp only [q11EdgeS005G025082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P03LogUp = N3.frac (426283477881) (549755813888) := by simp only [q11EdgeS005G025082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P03LogY = N3.frac (-246944672015) (1952078583537) := by simp only [q11EdgeS005G025082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P03LogH0 = N3.frac (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148) (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373) := by simp only [q11EdgeS005G025082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P03LogP6 = N3.frac (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625) (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281) := by simp only [q11EdgeS005G025082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (852566955761 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1952078583537 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-246944672015 : Int) * 1 < (0 : Int) * 1952078583537 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082P03LogY) = N3.frac (246944672015) (1952078583537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-246944672015) (1952078583537))
  have hInt18 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-246944672015 : Int) * (62200891201141840711754876377559859974732354102563316309409757763153295136898503029105193561634320307124203361866982432549148 : Int) * (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) = (-15360178676706671248057682102133390927489607371266337816797892889062490519747895354866866023010876915610240467064402334863616213227693220 : Int) * 1952078583537 * 61867660413459441757014995994926144061913653268740482486910406120716414816011299902236694167179429344945226905941666563139373 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0) = N3.frac (-15360178676706671248057682102133390927489607371266337816797892889062490519747895354866866023010876915610240467064402334863616213227693220) (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15360178676706671248057682102133390927489607371266337816797892889062490519747895354866866023010876915610240467064402334863616213227693220 : Int) * (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) = (-30720357353413342496115364204266781854979214742532675633595785778124981039495790709733732046021753831220480934128804669727232426455386440 : Int) * 1 * 120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) = N3.frac (-30720357353413342496115364204266781854979214742532675633595785778124981039495790709733732046021753831220480934128804669727232426455386440) (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5976746807671211116984341359596997170898913873234900844077513098227465602845756107005769451523450459208878957182826857430128542992672570357422696554399450830897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (246944672015 : Int) * (51427560657740577151415326689020939987863777668543198231507747422997705608289386479612284043196409886615224148978940735423010996337890625 : Int) * (5976746807671211116984341359596997170898913873234900844077513098227465602845756107005769451523450459208878957182826857430128542992672570357422696554399450830897 : Int) = (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 1952078583537 * 3061734736540091205673717686676864060012812441684383032285437153372111890786997083535520771432425374316842515747575530095183920847083441856776361281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) = N3.frac (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375) (5976746807671211116984341359596997170898913873234900844077513098227465602845756107005769451523450459208878957182826857430128542992672570357422696554399450830897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1952078583537 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-246944672015 : Int) * (-246944672015 : Int) * (3810610796303820287430369 : Int) = (60981671036595924160225 : Int) * 1952078583537 * 1952078583537 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) = N3.frac (60981671036595924160225) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082P03LogY ^ 2) = (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogY) := pow_two q11EdgeS005G025082P03LogY
  have hBridge39 : (q11EdgeS005G025082P03LogY ^ 2) = N3.frac (60981671036595924160225) (3810610796303820287430369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3810610796303820287430369 - (60981671036595924160225 : Int) * 1) * (3810610796303820287430369 : Int) = (3749629125267224363270144 : Int) * 1 * 3810610796303820287430369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2)) = N3.frac (3749629125267224363270144) (3810610796303820287430369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5976746807671211116984341359596997170898913873234900844077513098227465602845756107005769451523450459208878957182826857430128542992672570357422696554399450830897 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3810610796303820287430369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5881100196884311098810754172387621828566117647214755513843292782954621879260290272286086261181659456189436989784518635861362548835746820334258202669191603945472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3749629125267224363270144 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 3810610796303820287430369 * (5881100196884311098810754172387621828566117647214755513843292782954621879260290272286086261181659456189436989784518635861362548835746820334258202669191603945472 : Int) = (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 5976746807671211116984341359596997170898913873234900844077513098227465602845756107005769451523450459208878957182826857430128542992672570357422696554399450830897 * (3749629125267224363270144 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))) = N3.frac (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375) (5881100196884311098810754172387621828566117647214755513843292782954621879260290272286086261181659456189436989784518635861362548835746820334258202669191603945472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5881100196884311098810754172387621828566117647214755513843292782954621879260290272286086261181659456189436989784518635861362548835746820334258202669191603945472 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * (2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 : Int) = (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 1 * 5881100196884311098810754172387621828566117647214755513843292782954621879260290272286086261181659456189436989784518635861362548835746820334258202669191603945472 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2)))) = N3.frac (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375) (2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G025082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G025082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((426283477881 : Int) * 1099511627776 - (852566955761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (852566955761 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (852566955761 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (852566955761 : Int) = (1 : Int) * 1099511627776 * (852566955761 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) / q11EdgeS005G025082P03LogDown) = N3.frac (1) (852566955761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-30720357353413342496115364204266781854979214742532675633595785778124981039495790709733732046021753831220480934128804669727232426455386440 : Int) * 2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 - (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301) * (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Int) = (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555 : Int) * 120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 * 2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) = N3.frac (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555) (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555 : Int) * 1 + (0 : Int) * 226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672) * (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Int) = (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555 : Int) * 226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogK : Rat) * L2.lo)) = N3.frac (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555) (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-30720357353413342496115364204266781854979214742532675633595785778124981039495790709733732046021753831220480934128804669727232426455386440 : Int) * 2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 + (12699762099157264495613060842264351926770018656857281470138808726303629879536548609413430967412155531675699865975312017051158342774398766507568359375 : Int) * 120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301) * (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) = (-19198324444836675292826886131513752552168610213726923083666262287466140438720240084097588263397134251874056136128286318140413141757372666896347675986339351183935 : Int) * 120770534906654034835032583915043155339309607902443871053098020723553514065704258781344312527973090310204650309399669593722262221754302301 * 2940550098442155549405377086193810914283058823607377756921646391477310939630145136143043130590829728094718494892259317930681274417873410167129101334595801972736 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) = N3.frac (-19198324444836675292826886131513752552168610213726923083666262287466140438720240084097588263397134251874056136128286318140413141757372666896347675986339351183935) (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (852566955761 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-19198324444836675292826886131513752552168610213726923083666262287466140438720240084097588263397134251874056136128286318140413141757372666896347675986339351183935 : Int) * 852566955761 + (1 : Int) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224) * (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) = (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551 : Int) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 * 852566955761 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) / q11EdgeS005G025082P03LogDown)) = N3.frac (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551) (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551 : Int) * 1 + (0 : Int) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224) * (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Int) = (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551 : Int) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) / q11EdgeS005G025082P03LogDown)) + ((q11EdgeS005G025082P03LogK : Rat) * L2.hi)) = N3.frac (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551) (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 : Nat) := by decide +kernel
  have hInt114 : (-279682375724 : Int) * 226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 ≤ (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-57594973336465789241750877126865669026214540837903352124154808208799797860011479253741393276041071124603640360262916733781437475897996385476300438001183580895555 : Int) * 1099511627776 < ((-279682375724 : Int)+1) * 226422357580045977304214035636923440399795529417768087282966772143752942351521175483014321055493889063293324106703967480662458130176252582868940802763876751900672 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogK : Rat) * L2.lo))) = N3.frac (-279682375724) 1099511627776 := root129_rdn_cert (-279682375724 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 : Nat) := by decide +kernel
  have hInt118 : ((-279682375712 : Int)-1) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 < (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-19198324444748149554545157194143655962854991270646648728609694038352762803991281347061969995804806633787955228087687539576831213258472575478820887185470222975551 : Int) * 1099511627776 ≤ (-279682375712 : Int) * 75474119193348659101404678545641146799931843139256029094322257381250980783840391827671440351831296354431108035567989160220819376725417527622980267587958917300224 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) / q11EdgeS005G025082P03LogDown)) + ((q11EdgeS005G025082P03LogK : Rat) * L2.hi))) = N3.frac (-279682375712) 1099511627776 := root129_rup_cert (-279682375712 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082P03LogPositive.lo = N3.frac (-69920593931) (274877906944) := by simp only [q11EdgeS005G025082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082P03LogPositive.hi = N3.frac (-8740074241) (34359738368) := by simp only [q11EdgeS005G025082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-279682375724 : Int) * 274877906944 = (-69920593931 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogK : Rat) * L2.lo))) = q11EdgeS005G025082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-279682375712 : Int) * 34359738368 = (-8740074241 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082P03LogY * q11EdgeS005G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P03LogY) * q11EdgeS005G025082P03LogP6) / ((1 : Rat) - (q11EdgeS005G025082P03LogY ^ 2))))) + ((q11EdgeS005G025082P03LogUp - q11EdgeS005G025082P03LogDown) / q11EdgeS005G025082P03LogDown)) + ((q11EdgeS005G025082P03LogK : Rat) * L2.hi))) = q11EdgeS005G025082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082P03LogValue : QI := ⟨((-69920593931 : Rat) / 274877906944), ((-8740074241 : Rat) / 34359738368)⟩
theorem q11EdgeS005G025082P03LogValue_exact : logI q11EdgeS005G025082P03LogArgument = q11EdgeS005G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P03LogArgument q11EdgeS005G025082P03LogK q11EdgeS005G025082P03LogPositive q11EdgeS005G025082P03LogValue q11EdgeS005G025082P03LogK_exact q11EdgeS005G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03LogArgument = N3.frac (82213468264303051701204894494490530608185121) (106026469481950314074925918356317732126562500) := by simp only [q11EdgeS005G025082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (106026469481950314074925918356317732126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 106026469481950314074925918356317732126562500 < (82213468264303051701204894494490530608185121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P03LogPositive.lo = N3.frac (-69920593931) (274877906944) := by simp only [q11EdgeS005G025082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P03LogPositive.hi = N3.frac (-8740074241) (34359738368) := by simp only [q11EdgeS005G025082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P03LogValue.lo = N3.frac (-69920593931) (274877906944) := by simp only [q11EdgeS005G025082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P03LogValue.hi = N3.frac (-8740074241) (34359738368) := by simp only [q11EdgeS005G025082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-69920593931 : Int) * 274877906944 = (-69920593931 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P03LogPositive.lo = q11EdgeS005G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-8740074241 : Int) * 34359738368 = (-8740074241 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P03LogPositive.hi = q11EdgeS005G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P03AtanMagnitude : Rat := ((4786418920737933823761 : Rat) / 7700887103412500000000)
def q11EdgeS005G025082P03AtanReduced : Rat := ((4786418920737933823761 : Rat) / 7700887103412500000000)
def q11EdgeS005G025082P03AtanRatio : Rat := ((1871950738063367647522 : Rat) / 20188193127562933823761)
def q11EdgeS005G025082P03AtanDown : Rat := ((101952244567 : Rat) / 1099511627776)
def q11EdgeS005G025082P03AtanUp : Rat := ((12744030571 : Rat) / 137438953472)
def q11EdgeS005G025082P03AtanIndex : Nat := 2
theorem q11EdgeS005G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P03AtanArgument = q11EdgeS005G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P03AtanArgument = N3.frac (-4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4786418920737933823761 : Int) * 1 < (0 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P03AtanArgument) = N3.frac (4786418920737933823761) (7700887103412500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4786418920737933823761) (7700887103412500000000))
  have hBridge8 : q11EdgeS005G025082P03AtanMagnitude = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4786418920737933823761 : Int) * 7700887103412500000000 = (4786418920737933823761 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P03AtanArgument) = q11EdgeS005G025082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P03AtanMagnitude = q11EdgeS005G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P03AtanMagnitude = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4786418920737933823761 : Int) * 1 ≤ (1 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P03AtanReduced = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4786418920737933823761 : Int) * 7700887103412500000000 = (4786418920737933823761 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P03AtanMagnitude = q11EdgeS005G025082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P03AtanIndex_exact : atIdx q11EdgeS005G025082P03AtanReduced = q11EdgeS005G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P03AtanReduced = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 7700887103412500000000 ≤ (4786418920737933823761 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 7700887103412500000000 ≤ (4786418920737933823761 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4786418920737933823761 : Int) * 8 < (5 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G025082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G025082P03AtanIndex]
theorem q11EdgeS005G025082P03AtanRatio_exact : (q11EdgeS005G025082P03AtanReduced - (q11EdgeS005G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P03AtanReduced * ((q11EdgeS005G025082P03AtanIndex : Rat) / 4)) = q11EdgeS005G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P03AtanReduced = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G025082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4786418920737933823761 : Int) * 2 - (1 : Int) * 7700887103412500000000) * (7700887103412500000000 : Int) = (935975369031683823761 : Int) * 7700887103412500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P03AtanReduced - ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (935975369031683823761) (7700887103412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4786418920737933823761 : Int) * (1 : Int) * (15401774206825000000000 : Int) = (4786418920737933823761 : Int) * 7700887103412500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P03AtanReduced * ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4786418920737933823761) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 15401774206825000000000 + (4786418920737933823761 : Int) * 1) * (15401774206825000000000 : Int) = (20188193127562933823761 : Int) * 1 * 15401774206825000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P03AtanReduced * ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20188193127562933823761) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7700887103412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20188193127562933823761 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20188193127562933823761 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (935975369031683823761 : Int) * 15401774206825000000000 * (20188193127562933823761 : Int) = (1871950738063367647522 : Int) * 7700887103412500000000 * (20188193127562933823761 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P03AtanReduced - ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P03AtanReduced * ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1871950738063367647522) (20188193127562933823761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P03AtanRatio = N3.frac (1871950738063367647522) (20188193127562933823761) := by simp only [q11EdgeS005G025082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20188193127562933823761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20188193127562933823761 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1871950738063367647522 : Int) * 20188193127562933823761 = (1871950738063367647522 : Int) * 20188193127562933823761 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P03AtanReduced - ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P03AtanReduced * ((q11EdgeS005G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P03AtanDown_exact : rdn q11EdgeS005G025082P03AtanRatio = q11EdgeS005G025082P03AtanDown := by
  have hBridge1 : q11EdgeS005G025082P03AtanRatio = N3.frac (1871950738063367647522) (20188193127562933823761) := by simp only [q11EdgeS005G025082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20188193127562933823761 : Nat) := by decide +kernel
  have hInt3 : (101952244567 : Int) * 20188193127562933823761 ≤ (1871950738063367647522 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1871950738063367647522 : Int) * 1099511627776 < ((101952244567 : Int)+1) * 20188193127562933823761 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P03AtanRatio) = N3.frac (101952244567) 1099511627776 := root129_rdn_cert (101952244567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101952244567 : Int) * 1099511627776 = (101952244567 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P03AtanRatio) = q11EdgeS005G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P03AtanUp_exact : rup q11EdgeS005G025082P03AtanRatio = q11EdgeS005G025082P03AtanUp := by
  have hBridge1 : q11EdgeS005G025082P03AtanRatio = N3.frac (1871950738063367647522) (20188193127562933823761) := by simp only [q11EdgeS005G025082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20188193127562933823761 : Nat) := by decide +kernel
  have hInt3 : ((101952244568 : Int)-1) * 20188193127562933823761 < (1871950738063367647522 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1871950738063367647522 : Int) * 1099511627776 ≤ (101952244568 : Int) * 20188193127562933823761 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P03AtanRatio) = N3.frac (101952244568) 1099511627776 := root129_rup_cert (101952244568 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P03AtanUp = N3.frac (12744030571) (137438953472) := by simp only [q11EdgeS005G025082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101952244568 : Int) * 137438953472 = (12744030571 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P03AtanRatio) = q11EdgeS005G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P03AtanH0 : Rat := ((8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082P03AtanH1 : Rat := ((2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082P03AtanH2 : Rat := ((1216955290209645497420249921999155219713115676874665741809277784819560149813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082P03AtanH3 : Rat := ((143727895165016809188374526642960515202880617228319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082P03AtanH4 : Rat := ((13204635674210676492610535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P03AtanP1 : Rat := ((10394260172249381017489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082P03AtanP2 : Rat := ((108040644528409731939539687188099848923865121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082P03AtanP3 : Rat := ((1123002568405802285059015862070777080649813405167421477569578101169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082P03AtanP4 : Rat := ((11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082P03AtanP5 : Rat := ((121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082P03AtanP6 : Rat := ((1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082P03AtanH6_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 6 0 = q11EdgeS005G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P03AtanH5_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 5 1 = q11EdgeS005G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10394260172249381017489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH6)) = q11EdgeS005G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 5 0 q11EdgeS005G025082P03AtanH6 q11EdgeS005G025082P03AtanH5 q11EdgeS005G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39992c3979f63aa5 : q11EdgeS005G025082P03AtanH4 = N3.frac (13204635674210676492610535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanH4_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 4 2 = q11EdgeS005G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH4 = N3.frac (13204635674210676492610535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39992c3979f63aa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10394260172249381017489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10394260172249381017489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH5) = N3.frac (-10394260172249381017489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10394260172249381017489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204635674210676492610535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH5)) = N3.frac (13204635674210676492610535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204635674210676492610535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204635674210676492610535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH5)) = q11EdgeS005G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 4 1 q11EdgeS005G025082P03AtanH5 q11EdgeS005G025082P03AtanH4 q11EdgeS005G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_096c031b498a5304 : q11EdgeS005G025082P03AtanH3 = N3.frac (143727895165016809188374526642960515202880617228319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanH3_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 3 3 = q11EdgeS005G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH3 = N3.frac (143727895165016809188374526642960515202880617228319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_096c031b498a5304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH4 = N3.frac (13204635674210676492610535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39992c3979f63aa5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10394260172249381017489 : Int) * (13204635674210676492610535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137252418677511387684324542278786249008100646615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH4) = N3.frac (-137252418677511387684324542278786249008100646615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137252418677511387684324542278786249008100646615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143727895165016809188374526642960515202880617228319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH4)) = N3.frac (143727895165016809188374526642960515202880617228319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143727895165016809188374526642960515202880617228319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143727895165016809188374526642960515202880617228319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH4)) = q11EdgeS005G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 3 2 q11EdgeS005G025082P03AtanH4 q11EdgeS005G025082P03AtanH3 q11EdgeS005G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9961d59bba7b1718 : q11EdgeS005G025082P03AtanH2 = N3.frac (1216955290209645497420249921999155219713115676874665741809277784819560149813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanH2_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 2 4 = q11EdgeS005G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH2 = N3.frac (1216955290209645497420249921999155219713115676874665741809277784819560149813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9961d59bba7b1718
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH3 = N3.frac (143727895165016809188374526642960515202880617228319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_096c031b498a5304
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10394260172249381017489 : Int) * (143727895165016809188374526642960515202880617228319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1493945136354968596195049203137462351066132732027639233799062535245070991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH3) = N3.frac (-1493945136354968596195049203137462351066132732027639233799062535245070991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1493945136354968596195049203137462351066132732027639233799062535245070991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216955290209645497420249921999155219713115676874665741809277784819560149813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH3)) = N3.frac (1216955290209645497420249921999155219713115676874665741809277784819560149813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216955290209645497420249921999155219713115676874665741809277784819560149813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216955290209645497420249921999155219713115676874665741809277784819560149813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH3)) = q11EdgeS005G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 2 3 q11EdgeS005G025082P03AtanH3 q11EdgeS005G025082P03AtanH2 q11EdgeS005G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15ef8e4efbcec792 : q11EdgeS005G025082P03AtanH1 = N3.frac (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanH1_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 1 5 = q11EdgeS005G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH1 = N3.frac (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15ef8e4efbcec792
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH2 = N3.frac (1216955290209645497420249921999155219713115676874665741809277784819560149813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9961d59bba7b1718
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10394260172249381017489 : Int) * (1216955290209645497420249921999155219713115676874665741809277784819560149813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12649349904434305272585535184790575168090769759857661694078372389053508933518165056265803213079557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH2) = N3.frac (-12649349904434305272585535184790575168090769759857661694078372389053508933518165056265803213079557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12649349904434305272585535184790575168090769759857661694078372389053508933518165056265803213079557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH2)) = N3.frac (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH2)) = q11EdgeS005G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 1 4 q11EdgeS005G025082P03AtanH2 q11EdgeS005G025082P03AtanH1 q11EdgeS005G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9cf0ac5c27c99d0 : q11EdgeS005G025082P03AtanH0 = N3.frac (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanH0_exact : hsum (-q11EdgeS005G025082P03AtanDown ^ 2) 0 6 = q11EdgeS005G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge8 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (-10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P03AtanH0 = N3.frac (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9cf0ac5c27c99d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P03AtanH1 = N3.frac (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15ef8e4efbcec792
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10394260172249381017489 : Int) * (2454415676584216839893664535441042117198032953562076287594754684645610274343121670220255407198665723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25511835113263842781485942343394596801379191750511163329440438766246106520994974654513559359940785620305141629164927829547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH1) = N3.frac (-25511835113263842781485942343394596801379191750511163329440438766246106520994974654513559359940785620305141629164927829547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25511835113263842781485942343394596801379191750511163329440438766246106520994974654513559359940785620305141629164927829547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH1)) = N3.frac (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P03AtanDown ^ 2)) * q11EdgeS005G025082P03AtanH1)) = q11EdgeS005G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P03AtanDown ^ 2) 0 5 q11EdgeS005G025082P03AtanH1 q11EdgeS005G025082P03AtanH0 q11EdgeS005G025082P03AtanH1_exact hBridge33
theorem q11EdgeS005G025082P03AtanP0_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd342ff3b8b33476 : q11EdgeS005G025082P03AtanP1 = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP1_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP1 = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd342ff3b8b33476
  have hBridge2 : q11EdgeS005G025082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP0 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10394260172249381017489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10394260172249381017489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP0 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 0 q11EdgeS005G025082P03AtanP0 q11EdgeS005G025082P03AtanP1 q11EdgeS005G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0a6bccc06b4f2c0 : q11EdgeS005G025082P03AtanP2 = N3.frac (108040644528409731939539687188099848923865121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP2_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP2 = N3.frac (108040644528409731939539687188099848923865121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0a6bccc06b4f2c0
  have hBridge2 : q11EdgeS005G025082P03AtanP1 = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd342ff3b8b33476
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10394260172249381017489 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108040644528409731939539687188099848923865121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP1 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (108040644528409731939539687188099848923865121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108040644528409731939539687188099848923865121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108040644528409731939539687188099848923865121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP1 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 1 q11EdgeS005G025082P03AtanP1 q11EdgeS005G025082P03AtanP2 q11EdgeS005G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac9876628e6cabd8 : q11EdgeS005G025082P03AtanP3 = N3.frac (1123002568405802285059015862070777080649813405167421477569578101169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP3_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP3 = N3.frac (1123002568405802285059015862070777080649813405167421477569578101169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac9876628e6cabd8
  have hBridge2 : q11EdgeS005G025082P03AtanP2 = N3.frac (108040644528409731939539687188099848923865121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0a6bccc06b4f2c0
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108040644528409731939539687188099848923865121 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1123002568405802285059015862070777080649813405167421477569578101169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP2 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (1123002568405802285059015862070777080649813405167421477569578101169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1123002568405802285059015862070777080649813405167421477569578101169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1123002568405802285059015862070777080649813405167421477569578101169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP2 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 2 q11EdgeS005G025082P03AtanP2 q11EdgeS005G025082P03AtanP3 q11EdgeS005G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_427676726b32fa18 : q11EdgeS005G025082P03AtanP4 = N3.frac (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP4_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP4 = N3.frac (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_427676726b32fa18
  have hBridge2 : q11EdgeS005G025082P03AtanP3 = N3.frac (1123002568405802285059015862070777080649813405167421477569578101169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac9876628e6cabd8
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1123002568405802285059015862070777080649813405167421477569578101169 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP3 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP3 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 3 q11EdgeS005G025082P03AtanP3 q11EdgeS005G025082P03AtanP4 q11EdgeS005G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb843dd41115a2bb : q11EdgeS005G025082P03AtanP5 = N3.frac (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP5_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP5 = N3.frac (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb843dd41115a2bb
  have hBridge2 : q11EdgeS005G025082P03AtanP4 = N3.frac (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_427676726b32fa18
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11672780870114191748447318543137902252584988227468779536517500394295136518729977800344641 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP4 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP4 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 4 q11EdgeS005G025082P03AtanP4 q11EdgeS005G025082P03AtanP5 q11EdgeS005G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb01b56acbca9de7 : q11EdgeS005G025082P03AtanP6 = N3.frac (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanP6_exact : (q11EdgeS005G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P03AtanP6 = N3.frac (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb01b56acbca9de7
  have hBridge2 : q11EdgeS005G025082P03AtanP5 = N3.frac (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb843dd41115a2bb
  have hBridge3 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101952244567 : Int) * (101952244567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10394260172249381017489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P03AtanDown ^ 2) = (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanDown) := pow_two q11EdgeS005G025082P03AtanDown
  have hBridge10 : (q11EdgeS005G025082P03AtanDown ^ 2) = N3.frac (10394260172249381017489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121329921297622418353172217862982001521874654380458280954485724749213989609922020108571512989834580667448426449 : Int) * (10394260172249381017489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P03AtanP5 * (q11EdgeS005G025082P03AtanDown ^ 2)) = N3.frac (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P03AtanP5 * (q11EdgeS005G025082P03AtanDown ^ 2)) = q11EdgeS005G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P03AtanDown ^ 2) 5 q11EdgeS005G025082P03AtanP5 q11EdgeS005G025082P03AtanP6 q11EdgeS005G025082P03AtanP5_exact hBridge19
def q11EdgeS005G025082P03AtanSeries : QI := ⟨((14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273 : Rat) / (45045 * 2 ^ 520)), ((14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082P03AtanShifted : QI := ⟨((8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G025082P03AtanPositive : QI := ⟨((8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G025082P03AtanValue : QI := ⟨((-611447487241 : Rat) / 1099511627776), ((-611447487239 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2adbe37f804e01da : q11EdgeS005G025082P03AtanSeries.lo = N3.frac (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4694fa26192c6b4 : q11EdgeS005G025082P03AtanSeries.hi = N3.frac (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanSeries_exact : atser q11EdgeS005G025082P03AtanRatio = q11EdgeS005G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P03AtanRatio q11EdgeS005G025082P03AtanDown q11EdgeS005G025082P03AtanUp q11EdgeS005G025082P03AtanH0 q11EdgeS005G025082P03AtanP6 q11EdgeS005G025082P03AtanSeries
    q11EdgeS005G025082P03AtanDown_exact q11EdgeS005G025082P03AtanUp_exact q11EdgeS005G025082P03AtanH0_exact q11EdgeS005G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03AtanDown = N3.frac (101952244567) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P03AtanUp = N3.frac (12744030571) (137438953472) := by simp only [q11EdgeS005G025082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P03AtanH0 = N3.frac (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9cf0ac5c27c99d0
  have hBridge7 : q11EdgeS005G025082P03AtanP6 = N3.frac (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb01b56acbca9de7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101952244567 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101952244567 : Int) * (8921983992457874420376273988647041547751051380402748308628794231647097903767359764737207589755736800305099349256405136718293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (909616294021924296351175253854743761317325399166203946520268425923203776720682893406363370675425482055987529072621566089938479718764131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) = N3.frac (909616294021924296351175253854743761317325399166203946520268425923203776720682893406363370675425482055987529072621566089938479718764131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101952244567 : Int) * (1261134768646028640607761183875551687013182339530281692632916010525855140644318843722223420868640104859705484143558026557283599166561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) = N3.frac (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat)) = N3.frac (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((909616294021924296351175253854743761317325399166203946520268425923203776720682893406363370675425482055987529072621566089938479718764131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) - ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat))) = N3.frac (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((909616294021924296351175253854743761317325399166203946520268425923203776720682893406363370675425482055987529072621566089938479718764131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (128575520364946875420529015736809702486417403632756511029713775259501929575783776714294774817414967551361218742995168461124058537407224440324087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14295562109209038012390340495501805383332370828474909838308189109937885332896183297778843455313622035629721594756599976572864604196629171665155770918750771611183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) + ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat))) = N3.frac (14295562109209038012390340495501805383332370828474909838308189109937885332896183297778843455313622035629721594756599976572864604196629171665155770918750771611183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((12744030571 : Int) * 1099511627776 - (101952244567 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P03AtanUp - q11EdgeS005G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14295562109209038012390340495501805383332370828474909838308189109937885332896183297778843455313622035629721594756599976572864604196629171665155770918750771611183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) + ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P03AtanUp - q11EdgeS005G025082P03AtanDown)) = N3.frac (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P03AtanSeries.lo = N3.frac (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2adbe37f804e01da
  have hBridge52 : q11EdgeS005G025082P03AtanSeries.hi = N3.frac (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4694fa26192c6b4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) - ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat))) = q11EdgeS005G025082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanH0) + ((q11EdgeS005G025082P03AtanDown * q11EdgeS005G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P03AtanUp - q11EdgeS005G025082P03AtanDown)) = q11EdgeS005G025082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0872d84c239891f8 : q11EdgeS005G025082P03AtanShifted.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2785c6ccb45463c : q11EdgeS005G025082P03AtanShifted.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanShifted_exact : atanS q11EdgeS005G025082P03AtanReduced = q11EdgeS005G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P03AtanReduced q11EdgeS005G025082P03AtanRatio q11EdgeS005G025082P03AtanIndex q11EdgeS005G025082P03AtanSeries q11EdgeS005G025082P03AtanShifted
    q11EdgeS005G025082P03AtanIndex_exact q11EdgeS005G025082P03AtanRatio_exact q11EdgeS005G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P03AtanSeries.lo = N3.frac (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2adbe37f804e01da
  have hBridge9 : q11EdgeS005G025082P03AtanSeries.hi = N3.frac (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4694fa26192c6b4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14295562109208146984034211413655141117253314737236678965701014107316449416433634949406883273740991972840236909031469043326975647679193581939491538853379325688273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G025082P03AtanSeries.lo) = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14295562109349657175839324365564389430548404004717355441644532735428336058142508167753979797671941224042216590597494380685228365524954625729629311730372612589103 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G025082P03AtanSeries.hi) = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P03AtanShifted.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0872d84c239891f8
  have hBridge21 : q11EdgeS005G025082P03AtanShifted.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2785c6ccb45463c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G025082P03AtanSeries.lo) = q11EdgeS005G025082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G025082P03AtanSeries.hi) = q11EdgeS005G025082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_346c75a0cd95beaa : q11EdgeS005G025082P03AtanPositive.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2b1fe906c3b6432 : q11EdgeS005G025082P03AtanPositive.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P03AtanPositive_exact : atanP q11EdgeS005G025082P03AtanMagnitude = q11EdgeS005G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P03AtanMagnitude q11EdgeS005G025082P03AtanReduced q11EdgeS005G025082P03AtanShifted q11EdgeS005G025082P03AtanPositive
    q11EdgeS005G025082P03AtanReduced_exact q11EdgeS005G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03AtanMagnitude = N3.frac (4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4786418920737933823761 : Int) * 1 ≤ (1 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P03AtanShifted.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0872d84c239891f8
  have hBridge10 : q11EdgeS005G025082P03AtanShifted.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2785c6ccb45463c
  have hBridge11 : q11EdgeS005G025082P03AtanPositive.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_346c75a0cd95beaa
  have hBridge12 : q11EdgeS005G025082P03AtanPositive.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b1fe906c3b6432
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P03AtanShifted.lo = q11EdgeS005G025082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P03AtanShifted.hi = q11EdgeS005G025082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P03AtanValue_exact : atanI q11EdgeS005G025082P03AtanArgument = q11EdgeS005G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P03AtanArgument q11EdgeS005G025082P03AtanMagnitude q11EdgeS005G025082P03AtanPositive q11EdgeS005G025082P03AtanValue
    q11EdgeS005G025082P03AtanMagnitude_exact q11EdgeS005G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03AtanArgument = N3.frac (-4786418920737933823761) (7700887103412500000000) := by simp only [q11EdgeS005G025082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7700887103412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4786418920737933823761 : Int) * 1 < (0 : Int) * 7700887103412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P03AtanPositive.lo = N3.frac (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_346c75a0cd95beaa
  have hBridge10 : q11EdgeS005G025082P03AtanPositive.hi = N3.frac (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b1fe906c3b6432
  have hBridge11 : (-q11EdgeS005G025082P03AtanPositive.hi) = N3.frac (-1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-611447487241 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2500052423305228177623042954865194637070904970392312032793565840433634522640364079944890981244339860857976397446567813428033296661314884978248687883951864313968423736593874944 rfl
  have hInt14 : (-1639961894010418828110082454103303347663622095875340338431197262071679687585701328237558742893538588672945220836306570835674660780118060390759396394646162118965493382425876531 : Int) * 1099511627776 < ((-611447487241 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 448945175348406033071839643006789439161067848887885036051931353084172414540607226549447044932067194319257416283951054544170529760873265623494982621316974086031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P03AtanPositive.hi)) = N3.frac (-611447487241) 1099511627776 := root129_rdn_cert (-611447487241 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P03AtanPositive.lo) = N3.frac (-8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-611447487239 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12593693227694067450775860206233261744273646626078514254358094735273365088913490240702442667658063702625352425982419907621776474190377512666715625785198022875607823151332851711 rfl
  have hInt19 : (-8199809470038598676992241441009686525667738057327371252142151406197005821867109086636993112481854724710483585654232692094487264737088975257851351627722530316516815271028819713 : Int) * 1099511627776 ≤ (-611447487239 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2151294765574103602698552783126658636886217470322471089869391232315669596991366291769247463223971573260816642670174432239242657920563240342002726741146169124392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P03AtanPositive.lo)) = N3.frac (-611447487239) 1099511627776 := root129_rup_cert (-611447487239 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P03AtanValue.lo = N3.frac (-611447487241) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P03AtanValue.hi = N3.frac (-611447487239) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-611447487241 : Int) * 1099511627776 = (-611447487241 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P03AtanPositive.hi)) = q11EdgeS005G025082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-611447487239 : Int) * 1099511627776 = (-611447487239 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P03AtanPositive.lo)) = q11EdgeS005G025082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P03 : EV := ⟨⟨((59404862235 : Rat) / 549755813888), ((118809724475 : Rat) / 1099511627776)⟩, ⟨((-69920593931 : Rat) / 549755813888), ((-8740074241 : Rat) / 68719476736)⟩, ⟨((-611447487241 : Rat) / 1099511627776), ((-611447487239 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G025082P03AtU_exact : edge q11EdgeS005G025082P03U q11EdgeS005G025082Y = q11EdgeS005G025082P03 := by
  refine q11Edge082_exact q11EdgeS005G025082P03U q11EdgeS005G025082Y q11EdgeS005G025082P03LogArgument q11EdgeS005G025082P03AtanArgument q11EdgeS005G025082P03LogValue q11EdgeS005G025082P03AtanValue q11EdgeS005G025082P03
    q11EdgeS005G025082P03LogArgument_exact q11EdgeS005G025082P03AtanArgument_exact q11EdgeS005G025082P03LogValue_exact q11EdgeS005G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P03U = N3.frac (-4786418920737933823761) (10296915532427675211250) := by simp only [q11EdgeS005G025082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (10296915532427675211250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4786418920737933823761 : Int) * 1 < (0 : Int) * 10296915532427675211250 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P03LogValue.lo = N3.frac (-69920593931) (274877906944) := by simp only [q11EdgeS005G025082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P03LogValue.hi = N3.frac (-8740074241) (34359738368) := by simp only [q11EdgeS005G025082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-69920593931 : Int) * (549755813888 : Int) = (-69920593931 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) = N3.frac (-69920593931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-8740074241 : Int) * (68719476736 : Int) = (-8740074241 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) = N3.frac (-8740074241) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P03AtanValue.lo = N3.frac (-611447487241) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P03AtanValue.hi = N3.frac (-611447487239) (1099511627776) := by simp only [q11EdgeS005G025082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-8740074241 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-77459550977 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-77459550977) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (707598647383220680282058260480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4786418920737933823761 : Int) * (-77459550977 : Int) * (707598647383220680282058260480000 : Int) = (370753860388177307479267713364497 : Int) * 10296915532427675211250 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (370753860388177307479267713364497) (707598647383220680282058260480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-611447487241 : Int) * (70759864738322068028205826048 : Int) = (-29429300430676225258186953125 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.lo) = N3.frac (-29429300430676225258186953125) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (707598647383220680282058260480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (707598647383220680282058260480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((370753860388177307479267713364497 : Int) * 70759864738322068028205826048 + (-29429300430676225258186953125 : Int) * 707598647383220680282058260480000) * (707598647383220680282058260480000 : Int) = (76460856081415054897398182114497 : Int) * 707598647383220680282058260480000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.lo)) = N3.frac (76460856081415054897398182114497) (707598647383220680282058260480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-69920593931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-619676407819 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-619676407819) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10296915532427675211250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4786418920737933823761 : Int) * (-619676407819 : Int) * (5660789179065765442256466083840000 : Int) = (2966030883119777716596355508387259 : Int) * 10296915532427675211250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (2966030883119777716596355508387259) (5660789179065765442256466083840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-611447487239 : Int) * (70759864738322068028205826048 : Int) = (-29429300430579964169394296875 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.hi) = N3.frac (-29429300430579964169394296875) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5660789179065765442256466083840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2966030883119777716596355508387259 : Int) * 70759864738322068028205826048 + (-29429300430579964169394296875 : Int) * 5660789179065765442256466083840000) * (5660789179065765442256466083840000 : Int) = (611686848673380583044811758387259 : Int) * 5660789179065765442256466083840000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.hi)) = N3.frac (611686848673380583044811758387259) (5660789179065765442256466083840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (707598647383220680282058260480000 : Nat) := by decide +kernel
  have hInt79 : (118809724470 : Int) * 707598647383220680282058260480000 ≤ (76460856081415054897398182114497 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (76460856081415054897398182114497 : Int) * 1099511627776 < ((118809724470 : Int)+1) * 707598647383220680282058260480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.lo))) = N3.frac (118809724470) 1099511627776 := root129_rdn_cert (118809724470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5660789179065765442256466083840000 : Nat) := by decide +kernel
  have hInt83 : ((118809724475 : Int)-1) * 5660789179065765442256466083840000 < (611686848673380583044811758387259 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (611686848673380583044811758387259 : Int) * 1099511627776 ≤ (118809724475 : Int) * 5660789179065765442256466083840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.hi))) = N3.frac (118809724475) 1099511627776 := root129_rup_cert (118809724475 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P03.g.lo = N3.frac (59404862235) (549755813888) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (118809724470 : Int) * 549755813888 = (59404862235 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.lo))) = q11EdgeS005G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P03.g.hi = N3.frac (118809724475) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (118809724475 : Int) * 1099511627776 = (118809724475 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P03AtanValue.hi))) = q11EdgeS005G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P03.l.lo = N3.frac (-69920593931) (549755813888) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-69920593931 : Int) * 549755813888 = (-69920593931 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.lo) = q11EdgeS005G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P03.l.hi = N3.frac (-8740074241) (68719476736) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8740074241 : Int) * 68719476736 = (-8740074241 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P03LogValue.hi) = q11EdgeS005G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P03.a.lo = N3.frac (-611447487241) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-611447487241 : Int) * 1099511627776 = (-611447487241 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P03AtanValue.lo = q11EdgeS005G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P03.a.hi = N3.frac (-611447487239) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-611447487239 : Int) * 1099511627776 = (-611447487239 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P03AtanValue.hi = q11EdgeS005G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P03_exact : edge (q11EdgeS005G025082X - pinnedEdge 3) q11EdgeS005G025082Y = q11EdgeS005G025082P03 := by
  rw [q11EdgeS005G025082P03U_exact]
  exact q11EdgeS005G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
