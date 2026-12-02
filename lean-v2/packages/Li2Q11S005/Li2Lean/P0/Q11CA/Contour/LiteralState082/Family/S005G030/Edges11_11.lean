/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G030.Coordinates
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

def q11EdgeS005G030082F02U : Rat := ((58212950234577068261461 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082F02LogArgument : Rat := ((3534032528533404225946838819042133621057854521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082F02AtanArgument : Rat := ((58212950234577068261461 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082F02U_exact : q11EdgeS005G030082X + frequencyEdge 2 = q11EdgeS005G030082F02U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 2 + (5 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (58212950234577068261461 : Int) * 23413567211923171445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X + frequencyEdge 2) = N3.frac (58212950234577068261461) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082F02U = N3.frac (58212950234577068261461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58212950234577068261461 : Int) * 23413567211923171445000 = (58212950234577068261461 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X + frequencyEdge 2) = q11EdgeS005G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082F02LogArgument_exact : q11EdgeS005G030082F02U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082F02LogArgument := by
  have hBridge1 : q11EdgeS005G030082F02U = N3.frac (58212950234577068261461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58212950234577068261461 : Int) * (58212950234577068261461 : Int) * (548195129587243791871419225306863388025000000 : Int) = (3388747575013346346728433194042133621057854521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02U * q11EdgeS005G030082F02U) = N3.frac (3388747575013346346728433194042133621057854521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02U ^ 2) = (q11EdgeS005G030082F02U * q11EdgeS005G030082F02U) := pow_two q11EdgeS005G030082F02U
  have hBridge8 : (q11EdgeS005G030082F02U ^ 2) = N3.frac (3388747575013346346728433194042133621057854521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3388747575013346346728433194042133621057854521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082F02U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082F02LogArgument = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 = (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082F02U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082F02AtanArgument_exact : q11EdgeS005G030082F02U / q11EdgeS005G030082Y = q11EdgeS005G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G030082F02U = N3.frac (58212950234577068261461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58212950234577068261461 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (58212950234577068261461 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02U / q11EdgeS005G030082Y) = N3.frac (58212950234577068261461) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082F02AtanArgument = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (58212950234577068261461 : Int) * 12053420822325000000000 = (58212950234577068261461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F02U / q11EdgeS005G030082Y) = q11EdgeS005G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082F02LogK : Int := 3
def q11EdgeS005G030082F02LogDown : Rat := ((443011717947 : Rat) / 549755813888)
def q11EdgeS005G030082F02LogUp : Rat := ((886023435895 : Rat) / 1099511627776)
def q11EdgeS005G030082F02LogY : Rat := ((-106744095941 : Rat) / 992767531835)
theorem q11EdgeS005G030082F02LogK_exact : logRed q11EdgeS005G030082F02LogArgument = q11EdgeS005G030082F02LogK := by
  have hBridge1 : q11EdgeS005G030082F02LogArgument = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12163787769322026444121069480304440913872119 : Int) * 3534032528533404225946838819042133621057854521 + (78415913106209959783364689428131444069197948 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082F02LogArgument.num = (3534032528533404225946838819042133621057854521 : Int) ∧ q11EdgeS005G030082F02LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-12163787769322026444121069480304440913872119) (78415913106209959783364689428131444069197948) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3534032528533404225946838819042133621057854521 := by decide +kernel
  have hInt6 : (3534032528533404225946838819042133621057854521 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3534032528533404225946838819042133621057854521 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4385561036697950334971353802454907104200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3534032528533404225946838819042133621057854521 : Int) * 1 * (4385561036697950334971353802454907104200000000 : Int) = (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F02LogArgument / pow2z (3 : Int)) = N3.frac (3534032528533404225946838819042133621057854521) (4385561036697950334971353802454907104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4385561036697950334971353802454907104200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3534032528533404225946838819042133621057854521 : Int) * 3 ≤ (4 : Int) * 4385561036697950334971353802454907104200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4385561036697950334971353802454907104200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4385561036697950334971353802454907104200000000 ≤ (3534032528533404225946838819042133621057854521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 148 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3534032528533404225946838819042133621057854521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G030082F02LogDown_exact : rdn (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK) = q11EdgeS005G030082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogArgument = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4385561036697950334971353802454907104200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3534032528533404225946838819042133621057854521 : Int) * 1 * (4385561036697950334971353802454907104200000000 : Int) = (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK) = N3.frac (3534032528533404225946838819042133621057854521) (4385561036697950334971353802454907104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4385561036697950334971353802454907104200000000 : Nat) := by decide +kernel
  have hInt17 : (886023435894 : Int) * 4385561036697950334971353802454907104200000000 ≤ (3534032528533404225946838819042133621057854521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3534032528533404225946838819042133621057854521 : Int) * 1099511627776 < ((886023435894 : Int)+1) * 4385561036697950334971353802454907104200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK)) = N3.frac (886023435894) 1099511627776 := root129_rdn_cert (886023435894 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F02LogDown = N3.frac (443011717947) (549755813888) := by simp only [q11EdgeS005G030082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886023435894 : Int) * 549755813888 = (443011717947 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK)) = q11EdgeS005G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F02LogUp_exact : rup (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK) = q11EdgeS005G030082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogArgument = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4385561036697950334971353802454907104200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3534032528533404225946838819042133621057854521 : Int) * 1 * (4385561036697950334971353802454907104200000000 : Int) = (3534032528533404225946838819042133621057854521 : Int) * 548195129587243791871419225306863388025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK) = N3.frac (3534032528533404225946838819042133621057854521) (4385561036697950334971353802454907104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4385561036697950334971353802454907104200000000 : Nat) := by decide +kernel
  have hInt17 : ((886023435895 : Int)-1) * 4385561036697950334971353802454907104200000000 < (3534032528533404225946838819042133621057854521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3534032528533404225946838819042133621057854521 : Int) * 1099511627776 ≤ (886023435895 : Int) * 4385561036697950334971353802454907104200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK)) = N3.frac (886023435895) 1099511627776 := root129_rup_cert (886023435895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F02LogUp = N3.frac (886023435895) (1099511627776) := by simp only [q11EdgeS005G030082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886023435895 : Int) * 1099511627776 = (886023435895 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082F02LogArgument / pow2z q11EdgeS005G030082F02LogK)) = q11EdgeS005G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F02LogY_exact : logCoordinate q11EdgeS005G030082F02LogDown = q11EdgeS005G030082F02LogY := by
  have hBridge1 : q11EdgeS005G030082F02LogDown = N3.frac (443011717947) (549755813888) := by simp only [q11EdgeS005G030082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((443011717947 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-106744095941 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082F02LogDown - (1 : Rat)) = N3.frac (-106744095941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((443011717947 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (992767531835 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F02LogDown + (1 : Rat)) = N3.frac (992767531835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-106744095941 : Int) * 549755813888 * (992767531835 : Int) = (-106744095941 : Int) * 549755813888 * (992767531835 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082F02LogDown - (1 : Rat)) / (q11EdgeS005G030082F02LogDown + (1 : Rat))) = N3.frac (-106744095941) (992767531835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082F02LogDown = ((q11EdgeS005G030082F02LogDown - (1 : Rat)) / (q11EdgeS005G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082F02LogDown = N3.frac (-106744095941) (992767531835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-106744095941 : Int) * 992767531835 = (-106744095941 : Int) * 992767531835 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082F02LogDown = q11EdgeS005G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082F02LogH0 : Rat := ((92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084 : Rat) / 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875)
def q11EdgeS005G030082F02LogH1 : Rat := ((31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489 : Rat) / 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875)
def q11EdgeS005G030082F02LogH2 : Rat := ((19114126620617682976756647929200345088086658290884192897756316808749619744 : Rat) / 94780847152088378246079048752195456312670371090113056767785320873439546875)
def q11EdgeS005G030082F02LogH3 : Rat := ((97039759840310375520360199280664320160493021474943 : Rat) / 673168050580216879028726408553185476007232646033125)
def q11EdgeS005G030082F02LogH4 : Rat := ((10944009813087687837218804 : Rat) / 97573149854310016108255275)
def q11EdgeS005G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F02LogP1 : Rat := ((11394302018261412675481 : Rat) / 985587372265757738467225)
def q11EdgeS005G030082F02LogP2 : Rat := ((129830118483356102275596211428218134618581361 : Rat) / 971382468369721326159778367320613962492399200625)
def q11EdgeS005G030082F02LogP3 : Rat := ((1479323581066022774202189652693632031472575112690612879035688309641 : Rat) / 957382294465539174202818674264600568814852233233465219876619402762015625)
def q11EdgeS005G030082F02LogP4 : Rat := ((16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321 : Rat) / 943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625)
def q11EdgeS005G030082F02LogP5 : Rat := ((192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401 : Rat) / 929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625)
def q11EdgeS005G030082F02LogP6 : Rat := ((2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881 : Rat) / 916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625)
theorem q11EdgeS005G030082F02LogH6_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 6 0 = q11EdgeS005G030082F02LogH6 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082F02LogH5_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 5 1 = q11EdgeS005G030082F02LogH5 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 985587372265757738467225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH6)) = q11EdgeS005G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 5 0 q11EdgeS005G030082F02LogH6 q11EdgeS005G030082F02LogH5 q11EdgeS005G030082F02LogH6_exact hBridge32
theorem q11EdgeS005G030082F02LogH4_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 4 2 = q11EdgeS005G030082F02LogH4 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH4 = N3.frac (10944009813087687837218804) (97573149854310016108255275) := by simp only [q11EdgeS005G030082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10841461094923335123139475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (1 : Int) * (10841461094923335123139475 : Int) = (11394302018261412675481 : Int) * 985587372265757738467225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH5) = N3.frac (11394302018261412675481) (10841461094923335123139475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10841461094923335123139475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97573149854310016108255275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10841461094923335123139475 + (11394302018261412675481 : Int) * 9) * (97573149854310016108255275 : Int) = (10944009813087687837218804 : Int) * 9 * 10841461094923335123139475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH5)) = N3.frac (10944009813087687837218804) (97573149854310016108255275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97573149854310016108255275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97573149854310016108255275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10944009813087687837218804 : Int) * 97573149854310016108255275 = (10944009813087687837218804 : Int) * 97573149854310016108255275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH5)) = q11EdgeS005G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 4 1 q11EdgeS005G030082F02LogH5 q11EdgeS005G030082F02LogH4 q11EdgeS005G030082F02LogH5_exact hBridge32
theorem q11EdgeS005G030082F02LogH3_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 3 3 = q11EdgeS005G030082F02LogH3 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH3 = N3.frac (97039759840310375520360199280664320160493021474943) (673168050580216879028726408553185476007232646033125) := by simp only [q11EdgeS005G030082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH4 = N3.frac (10944009813087687837218804) (97573149854310016108255275) := by simp only [q11EdgeS005G030082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97573149854310016108255275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (96166864368602411289818058364740782286747520861875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (10944009813087687837218804 : Int) * (96166864368602411289818058364740782286747520861875 : Int) = (124699353101137747220305845131933981963642944724 : Int) * 985587372265757738467225 * 97573149854310016108255275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH4) = N3.frac (124699353101137747220305845131933981963642944724) (96166864368602411289818058364740782286747520861875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (96166864368602411289818058364740782286747520861875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (673168050580216879028726408553185476007232646033125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 96166864368602411289818058364740782286747520861875 + (124699353101137747220305845131933981963642944724 : Int) * 7) * (673168050580216879028726408553185476007232646033125 : Int) = (97039759840310375520360199280664320160493021474943 : Int) * 7 * 96166864368602411289818058364740782286747520861875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH4)) = N3.frac (97039759840310375520360199280664320160493021474943) (673168050580216879028726408553185476007232646033125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673168050580216879028726408553185476007232646033125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (673168050580216879028726408553185476007232646033125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97039759840310375520360199280664320160493021474943 : Int) * 673168050580216879028726408553185476007232646033125 = (97039759840310375520360199280664320160493021474943 : Int) * 673168050580216879028726408553185476007232646033125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH4)) = q11EdgeS005G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 3 2 q11EdgeS005G030082F02LogH4 q11EdgeS005G030082F02LogH3 q11EdgeS005G030082F02LogH4_exact hBridge32
theorem q11EdgeS005G030082F02LogH2_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 2 4 = q11EdgeS005G030082F02LogH2 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH2 = N3.frac (19114126620617682976756647929200345088086658290884192897756316808749619744) (94780847152088378246079048752195456312670371090113056767785320873439546875) := by simp only [q11EdgeS005G030082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH3 = N3.frac (97039759840310375520360199280664320160493021474943) (673168050580216879028726408553185476007232646033125) := by simp only [q11EdgeS005G030082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (673168050580216879028726408553185476007232646033125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (97039759840310375520360199280664320160493021474943 : Int) * (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) = (157957190200007327540838178761253825552584072861581544199252634061710369 : Int) * 985587372265757738467225 * 673168050580216879028726408553185476007232646033125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH3) = N3.frac (157957190200007327540838178761253825552584072861581544199252634061710369) (94780847152088378246079048752195456312670371090113056767785320873439546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94780847152088378246079048752195456312670371090113056767785320873439546875 + (157957190200007327540838178761253825552584072861581544199252634061710369 : Int) * 5) * (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) = (19114126620617682976756647929200345088086658290884192897756316808749619744 : Int) * 5 * 94780847152088378246079048752195456312670371090113056767785320873439546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH3)) = N3.frac (19114126620617682976756647929200345088086658290884192897756316808749619744) (94780847152088378246079048752195456312670371090113056767785320873439546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19114126620617682976756647929200345088086658290884192897756316808749619744 : Int) * 94780847152088378246079048752195456312670371090113056767785320873439546875 = (19114126620617682976756647929200345088086658290884192897756316808749619744 : Int) * 94780847152088378246079048752195456312670371090113056767785320873439546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH3)) = q11EdgeS005G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 2 3 q11EdgeS005G030082F02LogH3 q11EdgeS005G030082F02LogH2 q11EdgeS005G030082F02LogH3_exact hBridge32
theorem q11EdgeS005G030082F02LogH1_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 1 5 = q11EdgeS005G030082F02LogH1 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH1 = N3.frac (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489) (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875) := by simp only [q11EdgeS005G030082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH2 = N3.frac (19114126620617682976756647929200345088086658290884192897756316808749619744) (94780847152088378246079048752195456312670371090113056767785320873439546875) := by simp only [q11EdgeS005G030082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94780847152088378246079048752195456312670371090113056767785320873439546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (19114126620617682976756647929200345088086658290884192897756316808749619744 : Int) * (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) = (217792131530608260527920794158376036834507618797043400102206715904716889364735333279520422296864 : Int) * 985587372265757738467225 * 94780847152088378246079048752195456312670371090113056767785320873439546875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH2) = N3.frac (217792131530608260527920794158376036834507618797043400102206715904716889364735333279520422296864) (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 + (217792131530608260527920794158376036834507618797043400102206715904716889364735333279520422296864 : Int) * 3) * (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) = (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489 : Int) * 3 * 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH2)) = N3.frac (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489) (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489 : Int) * 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 = (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489 : Int) * 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH2)) = q11EdgeS005G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 1 4 q11EdgeS005G030082F02LogH2 q11EdgeS005G030082F02LogH1 q11EdgeS005G030082F02LogH2_exact hBridge32
theorem q11EdgeS005G030082F02LogH0_exact : hsum (q11EdgeS005G030082F02LogY ^ 2) 0 6 = q11EdgeS005G030082F02LogH0 := by
  have hBridge1 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge8 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F02LogH0 = N3.frac (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084) (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875) := by simp only [q11EdgeS005G030082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F02LogH1 = N3.frac (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489) (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875) := by simp only [q11EdgeS005G030082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11394302018261412675481 : Int) * (31356060826780345799341837345270731673216198252712684546390474356998156455584747767392107435187489 : Int) * (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) = (357280427163310914337452147425558369929789388630150109674523336815179243287144630070855925204240122375688156302348257209 : Int) * 985587372265757738467225 * 93414806085749212616441749653337066909145071901746923438864802923280318698660037302337761038671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH1) = N3.frac (357280427163310914337452147425558369929789388630150109674523336815179243287144630070855925204240122375688156302348257209) (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 + (357280427163310914337452147425558369929789388630150109674523336815179243287144630070855925204240122375688156302348257209 : Int) * 1) * (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) = (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084 : Int) * 1 * 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH1)) = N3.frac (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084) (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084 : Int) * 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 = (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084 : Int) * 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F02LogY ^ 2) * q11EdgeS005G030082F02LogH1)) = q11EdgeS005G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 0 5 q11EdgeS005G030082F02LogH1 q11EdgeS005G030082F02LogH0 q11EdgeS005G030082F02LogH1_exact hBridge32
theorem q11EdgeS005G030082F02LogP0_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F02LogP0 := by
  have hBridge1 : q11EdgeS005G030082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082F02LogP1_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F02LogP1 := by
  have hBridge1 : q11EdgeS005G030082F02LogP1 = N3.frac (11394302018261412675481) (985587372265757738467225) := by simp only [q11EdgeS005G030082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (11394302018261412675481 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 1 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP0 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11394302018261412675481 : Int) * 985587372265757738467225 = (11394302018261412675481 : Int) * 985587372265757738467225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP0 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 0 q11EdgeS005G030082F02LogP0 q11EdgeS005G030082F02LogP1 q11EdgeS005G030082F02LogP0_exact hBridge19
theorem q11EdgeS005G030082F02LogP2_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F02LogP2 := by
  have hBridge1 : q11EdgeS005G030082F02LogP2 = N3.frac (129830118483356102275596211428218134618581361) (971382468369721326159778367320613962492399200625) := by simp only [q11EdgeS005G030082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP1 = N3.frac (11394302018261412675481) (985587372265757738467225) := by simp only [q11EdgeS005G030082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (971382468369721326159778367320613962492399200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11394302018261412675481 : Int) * (11394302018261412675481 : Int) * (971382468369721326159778367320613962492399200625 : Int) = (129830118483356102275596211428218134618581361 : Int) * 985587372265757738467225 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP1 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (129830118483356102275596211428218134618581361) (971382468369721326159778367320613962492399200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971382468369721326159778367320613962492399200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (971382468369721326159778367320613962492399200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129830118483356102275596211428218134618581361 : Int) * 971382468369721326159778367320613962492399200625 = (129830118483356102275596211428218134618581361 : Int) * 971382468369721326159778367320613962492399200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP1 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 1 q11EdgeS005G030082F02LogP1 q11EdgeS005G030082F02LogP2 q11EdgeS005G030082F02LogP1_exact hBridge19
theorem q11EdgeS005G030082F02LogP3_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F02LogP3 := by
  have hBridge1 : q11EdgeS005G030082F02LogP3 = N3.frac (1479323581066022774202189652693632031472575112690612879035688309641) (957382294465539174202818674264600568814852233233465219876619402762015625) := by simp only [q11EdgeS005G030082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP2 = N3.frac (129830118483356102275596211428218134618581361) (971382468369721326159778367320613962492399200625) := by simp only [q11EdgeS005G030082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (971382468369721326159778367320613962492399200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (957382294465539174202818674264600568814852233233465219876619402762015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129830118483356102275596211428218134618581361 : Int) * (11394302018261412675481 : Int) * (957382294465539174202818674264600568814852233233465219876619402762015625 : Int) = (1479323581066022774202189652693632031472575112690612879035688309641 : Int) * 971382468369721326159778367320613962492399200625 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP2 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (1479323581066022774202189652693632031472575112690612879035688309641) (957382294465539174202818674264600568814852233233465219876619402762015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (957382294465539174202818674264600568814852233233465219876619402762015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (957382294465539174202818674264600568814852233233465219876619402762015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1479323581066022774202189652693632031472575112690612879035688309641 : Int) * 957382294465539174202818674264600568814852233233465219876619402762015625 = (1479323581066022774202189652693632031472575112690612879035688309641 : Int) * 957382294465539174202818674264600568814852233233465219876619402762015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP2 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 2 q11EdgeS005G030082F02LogP2 q11EdgeS005G030082F02LogP3 q11EdgeS005G030082F02LogP2_exact hBridge19
theorem q11EdgeS005G030082F02LogP4_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F02LogP4 := by
  have hBridge1 : q11EdgeS005G030082F02LogP4 = N3.frac (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321) (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625) := by simp only [q11EdgeS005G030082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP3 = N3.frac (1479323581066022774202189652693632031472575112690612879035688309641) (957382294465539174202818674264600568814852233233465219876619402762015625) := by simp only [q11EdgeS005G030082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (957382294465539174202818674264600568814852233233465219876619402762015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1479323581066022774202189652693632031472575112690612879035688309641 : Int) * (11394302018261412675481 : Int) * (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 : Int) = (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321 : Int) * 957382294465539174202818674264600568814852233233465219876619402762015625 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP3 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321) (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321 : Int) * 943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 = (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321 : Int) * 943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP3 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 3 q11EdgeS005G030082F02LogP3 q11EdgeS005G030082F02LogP4 q11EdgeS005G030082F02LogP3_exact hBridge19
theorem q11EdgeS005G030082F02LogP5_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F02LogP5 := by
  have hBridge1 : q11EdgeS005G030082F02LogP5 = N3.frac (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401) (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625) := by simp only [q11EdgeS005G030082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP4 = N3.frac (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321) (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625) := by simp only [q11EdgeS005G030082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16855859665402283822554570907213642934316618645945794793738321389863810651843648176612321 : Int) * (11394302018261412675481 : Int) * (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 : Int) = (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401 : Int) * 943583899856052652691330804579162292011566382845928519584492958821013320188485225276139000390625 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP4 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401) (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401 : Int) * 929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 = (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401 : Int) * 929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP4 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 4 q11EdgeS005G030082F02LogP4 q11EdgeS005G030082F02LogP5 q11EdgeS005G030082F02LogP4_exact hBridge19
theorem q11EdgeS005G030082F02LogP6_exact : (q11EdgeS005G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F02LogP6 := by
  have hBridge1 : q11EdgeS005G030082F02LogP6 = N3.frac (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881) (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625) := by simp only [q11EdgeS005G030082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F02LogP5 = N3.frac (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401) (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625) := by simp only [q11EdgeS005G030082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge10 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge9.trans hBridge8
  have hInt11 : (929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192060755805024382713807385667410216676595933090760915965504310867189917595794125055972224249107672043519201401 : Int) * (11394302018261412675481 : Int) * (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 : Int) = (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881 : Int) * 929984376371402835539506521066214016833561552702053024144211016336559237797628067367047327342575202684537660863759765625 * 985587372265757738467225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F02LogP5 * (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881) (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881 : Int) * 916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 = (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881 : Int) * 916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F02LogP5 * (q11EdgeS005G030082F02LogY ^ 2)) = q11EdgeS005G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02LogY ^ 2) 5 q11EdgeS005G030082F02LogP5 q11EdgeS005G030082F02LogP6 q11EdgeS005G030082F02LogP5_exact hBridge19
def q11EdgeS005G030082F02LogPositive : QI := ⟨((1024504900467 : Rat) / 549755813888), ((2049009800937 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F02LogPositive_exact : logPos q11EdgeS005G030082F02LogArgument q11EdgeS005G030082F02LogK = q11EdgeS005G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082F02LogArgument q11EdgeS005G030082F02LogK q11EdgeS005G030082F02LogDown q11EdgeS005G030082F02LogUp q11EdgeS005G030082F02LogY q11EdgeS005G030082F02LogH0 q11EdgeS005G030082F02LogP6 q11EdgeS005G030082F02LogPositive
    q11EdgeS005G030082F02LogDown_exact q11EdgeS005G030082F02LogUp_exact q11EdgeS005G030082F02LogY_exact q11EdgeS005G030082F02LogH0_exact q11EdgeS005G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02LogDown = N3.frac (443011717947) (549755813888) := by simp only [q11EdgeS005G030082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F02LogUp = N3.frac (886023435895) (1099511627776) := by simp only [q11EdgeS005G030082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F02LogY = N3.frac (-106744095941) (992767531835) := by simp only [q11EdgeS005G030082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082F02LogH0 = N3.frac (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084) (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875) := by simp only [q11EdgeS005G030082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F02LogP6 = N3.frac (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881) (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625) := by simp only [q11EdgeS005G030082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (443011717947 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (992767531835 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-106744095941 : Int) * 1 < (0 : Int) * 992767531835 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082F02LogY) = N3.frac (106744095941) (992767531835) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106744095941) (992767531835))
  have hInt18 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-106744095941 : Int) * (92425733687932191632748597732980746036452383106133399499951413954134543785252323299408541332119185188144916581814565054084 : Int) * (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) = (-9865901384201949617548513753942511854820828665559191181767295155958743915435239299165215004510594248570087111420655708004328349873044 : Int) * 992767531835 * 92068453260768880718411145585555187666522593717503249390276890617319364541965178669337685406914945065769228425512216796875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0) = N3.frac (-9865901384201949617548513753942511854820828665559191181767295155958743915435239299165215004510594248570087111420655708004328349873044) (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9865901384201949617548513753942511854820828665559191181767295155958743915435239299165215004510594248570087111420655708004328349873044 : Int) * (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) = (-19731802768403899235097027507885023709641657331118382363534590311917487830870478598330430009021188497140174222841311416008656699746088 : Int) * 1 * 91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) = N3.frac (-19731802768403899235097027507885023709641657331118382363534590311917487830870478598330430009021188497140174222841311416008656699746088) (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (909951715881730972109348834405237079857704684297460051093143311965918953934990738820094857760382821303158440988406087941572404254618996950066884139404296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (106744095941 : Int) * (2188398257498001654525034236841133384919370011356432948926093660346370098258241967056673139057299280283334763120902588323031893548881 : Int) * (909951715881730972109348834405237079857704684297460051093143311965918953934990738820094857760382821303158440988406087941572404254618996950066884139404296875 : Int) = (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 992767531835 * 916580857756100361307047049984406463350306011770599023815871680718440116405351336597677761583967324955297842683709192842926717584980312744140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) = N3.frac (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021) (909951715881730972109348834405237079857704684297460051093143311965918953934990738820094857760382821303158440988406087941572404254618996950066884139404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (992767531835 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-106744095941 : Int) * (-106744095941 : Int) * (985587372265757738467225 : Int) = (11394302018261412675481 : Int) * 992767531835 * 992767531835 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) = N3.frac (11394302018261412675481) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082F02LogY ^ 2) = (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogY) := pow_two q11EdgeS005G030082F02LogY
  have hBridge39 : (q11EdgeS005G030082F02LogY ^ 2) = N3.frac (11394302018261412675481) (985587372265757738467225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 985587372265757738467225 - (11394302018261412675481 : Int) * 1) * (985587372265757738467225 : Int) = (974193070247496325791744 : Int) * 1 * 985587372265757738467225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2)) = N3.frac (974193070247496325791744) (985587372265757738467225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (909951715881730972109348834405237079857704684297460051093143311965918953934990738820094857760382821303158440988406087941572404254618996950066884139404296875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (985587372265757738467225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (899431832039311061073245980947078593069121073382326137873459024988132461302722413836234895498368984738886458793245057834759788545322449059079782400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (974193070247496325791744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 985587372265757738467225 * (899431832039311061073245980947078593069121073382326137873459024988132461302722413836234895498368984738886458793245057834759788545322449059079782400000000000 : Int) = (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 909951715881730972109348834405237079857704684297460051093143311965918953934990738820094857760382821303158440988406087941572404254618996950066884139404296875 * (974193070247496325791744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))) = N3.frac (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021) (899431832039311061073245980947078593069121073382326137873459024988132461302722413836234895498368984738886458793245057834759788545322449059079782400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (899431832039311061073245980947078593069121073382326137873459024988132461302722413836234895498368984738886458793245057834759788545322449059079782400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * (449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 : Int) = (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 1 * 899431832039311061073245980947078593069121073382326137873459024988132461302722413836234895498368984738886458793245057834759788545322449059079782400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2)))) = N3.frac (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021) (449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G030082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G030082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((886023435895 : Int) * 549755813888 - (443011717947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (886023435894 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (443011717947 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (886023435894 : Int) = (1 : Int) * 1099511627776 * (443011717947 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) / q11EdgeS005G030082F02LogDown) = N3.frac (1) (886023435894) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-19731802768403899235097027507885023709641657331118382363534590311917487830870478598330430009021188497140174222841311416008656699746088 : Int) * 449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 - (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625) * (2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000 : Int) = (-640752850683856493458704613920926306054223872187089771895715651767360579772944705372869270230039170765558130049280678824419659368627416900127002146431023921 : Int) * 91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 * 449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) = N3.frac (-640752850683856493458704613920926306054223872187089771895715651767360579772944705372869270230039170765558130049280678824419659368627416900127002146431023921) (2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-640752850683856493458704613920926306054223872187089771895715651767360579772944705372869270230039170765558130049280678824419659368627416900127002146431023921 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000) * (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Int) = (270082503432954077052951257634022570659916071829692916829542830043862190199522822949473542345583057398349493729460994475386989761743493185914759111832625031476787379 : Int) * 2968125045729726501541711737125359357128099542161676254982414782460837122298983965659575155144617649638325314017708690854707302199564081894963281920000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogK : Rat) * L2.lo)) = N3.frac (270082503432954077052951257634022570659916071829692916829542830043862190199522822949473542345583057398349493729460994475386989761743493185914759111832625031476787379) (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-19731802768403899235097027507885023709641657331118382363534590311917487830870478598330430009021188497140174222841311416008656699746088 : Int) * 449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 + (233598593555483911226396991363679658815011315041509338247700494598364797059571377525490078939809988670914535617998134470468942744984652437192021 : Int) * 91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625) * (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) = (-3203764253403864960118861131463689328841116503453658112685838642512454666221231450258414640233513508617763190994123034771310419968086134279466023671300446219 : Int) * 91402571103559579345192554645726479487873868422188178135777657345394415040277385708073163535574647654718328649688086615073023291015625 * 449715916019655530536622990473539296534560536691163068936729512494066230651361206918117447749184492369443229396622528917379894272661224529539891200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) = N3.frac (-3203764253403864960118861131463689328841116503453658112685838642512454666221231450258414640233513508617763190994123034771310419968086134279466023671300446219) (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (886023435894 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3203764253403864960118861131463689328841116503453658112685838642512454666221231450258414640233513508617763190994123034771310419968086134279466023671300446219 : Int) * 886023435894 + (1 : Int) * 14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000) * (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) = (-3203764253387115261829363402504750913181336744709695100698796281089479208692657020868802186073105954887179602973056866381243639269950497983497665271300446219 : Int) * 14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 * 886023435894 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) / q11EdgeS005G030082F02LogDown)) = N3.frac (-3203764253387115261829363402504750913181336744709695100698796281089479208692657020868802186073105954887179602973056866381243639269950497983497665271300446219) (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3203764253387115261829363402504750913181336744709695100698796281089479208692657020868802186073105954887179602973056866381243639269950497983497665271300446219 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000) * (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Int) = (270082503433268209919246975825290407716682754371515515942205949876672237406522849587485815020500778672036062817356656511377512586777206241383098516069423221070776141 : Int) * 14840625228648632507708558685626796785640497710808381274912073912304185611494919828297875775723088248191626570088543454273536510997820409474816409600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) / q11EdgeS005G030082F02LogDown)) + ((q11EdgeS005G030082F02LogK : Rat) * L2.hi)) = N3.frac (270082503433268209919246975825290407716682754371515515942205949876672237406522849587485815020500778672036062817356656511377512586777206241383098516069423221070776141) (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2049009800934 : Int) * 144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 ≤ (270082503432954077052951257634022570659916071829692916829542830043862190199522822949473542345583057398349493729460994475386989761743493185914759111832625031476787379 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (270082503432954077052951257634022570659916071829692916829542830043862190199522822949473542345583057398349493729460994475386989761743493185914759111832625031476787379 : Int) * 1099511627776 < ((2049009800934 : Int)+1) * 144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogK : Rat) * L2.lo))) = N3.frac (2049009800934) 1099511627776 := root129_rdn_cert (2049009800934 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2049009800937 : Int)-1) * 144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 < (270082503433268209919246975825290407716682754371515515942205949876672237406522849587485815020500778672036062817356656511377512586777206241383098516069423221070776141 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (270082503433268209919246975825290407716682754371515515942205949876672237406522849587485815020500778672036062817356656511377512586777206241383098516069423221070776141 : Int) * 1099511627776 ≤ (2049009800937 : Int) * 144927980748521801833091393414324187359770485457113098387813221799845562612255076448221443122295783673746353223520932170640004990213089936277504000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) / q11EdgeS005G030082F02LogDown)) + ((q11EdgeS005G030082F02LogK : Rat) * L2.hi))) = N3.frac (2049009800937) 1099511627776 := root129_rup_cert (2049009800937 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082F02LogPositive.lo = N3.frac (1024504900467) (549755813888) := by simp only [q11EdgeS005G030082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082F02LogPositive.hi = N3.frac (2049009800937) (1099511627776) := by simp only [q11EdgeS005G030082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2049009800934 : Int) * 549755813888 = (1024504900467 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogK : Rat) * L2.lo))) = q11EdgeS005G030082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2049009800937 : Int) * 1099511627776 = (2049009800937 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082F02LogY * q11EdgeS005G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082F02LogY) * q11EdgeS005G030082F02LogP6) / ((1 : Rat) - (q11EdgeS005G030082F02LogY ^ 2))))) + ((q11EdgeS005G030082F02LogUp - q11EdgeS005G030082F02LogDown) / q11EdgeS005G030082F02LogDown)) + ((q11EdgeS005G030082F02LogK : Rat) * L2.hi))) = q11EdgeS005G030082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082F02LogValue : QI := ⟨((1024504900467 : Rat) / 549755813888), ((2049009800937 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F02LogValue_exact : logI q11EdgeS005G030082F02LogArgument = q11EdgeS005G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082F02LogArgument q11EdgeS005G030082F02LogK q11EdgeS005G030082F02LogPositive q11EdgeS005G030082F02LogValue q11EdgeS005G030082F02LogK_exact q11EdgeS005G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02LogArgument = N3.frac (3534032528533404225946838819042133621057854521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (3534032528533404225946838819042133621057854521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F02LogPositive.lo = N3.frac (1024504900467) (549755813888) := by simp only [q11EdgeS005G030082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082F02LogPositive.hi = N3.frac (2049009800937) (1099511627776) := by simp only [q11EdgeS005G030082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082F02LogValue.lo = N3.frac (1024504900467) (549755813888) := by simp only [q11EdgeS005G030082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082F02LogValue.hi = N3.frac (2049009800937) (1099511627776) := by simp only [q11EdgeS005G030082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1024504900467 : Int) * 549755813888 = (1024504900467 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F02LogPositive.lo = q11EdgeS005G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2049009800937 : Int) * 1099511627776 = (2049009800937 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082F02LogPositive.hi = q11EdgeS005G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082F02AtanMagnitude : Rat := ((58212950234577068261461 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082F02AtanReduced : Rat := ((12053420822325000000000 : Rat) / 58212950234577068261461)
def q11EdgeS005G030082F02AtanRatio : Rat := ((-9999266945277068261461 : Rat) / 244905221760633273045844)
def q11EdgeS005G030082F02AtanDown : Rat := ((-44892102327 : Rat) / 1099511627776)
def q11EdgeS005G030082F02AtanUp : Rat := ((-22446051163 : Rat) / 549755813888)
def q11EdgeS005G030082F02AtanIndex : Nat := 1
theorem q11EdgeS005G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082F02AtanArgument = q11EdgeS005G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082F02AtanArgument = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12053420822325000000000 ≤ (58212950234577068261461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F02AtanMagnitude = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (58212950234577068261461 : Int) * 12053420822325000000000 = (58212950234577068261461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F02AtanArgument = q11EdgeS005G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082F02AtanMagnitude = q11EdgeS005G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G030082F02AtanMagnitude = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12053420822325000000000 < (58212950234577068261461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12053420822325000000000 * (58212950234577068261461 : Int) = (12053420822325000000000 : Int) * 1 * (58212950234577068261461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082F02AtanMagnitude) = N3.frac (12053420822325000000000) (58212950234577068261461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082F02AtanReduced = N3.frac (12053420822325000000000) (58212950234577068261461) := by simp only [q11EdgeS005G030082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12053420822325000000000 : Int) * 58212950234577068261461 = (12053420822325000000000 : Int) * 58212950234577068261461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082F02AtanMagnitude) = q11EdgeS005G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082F02AtanIndex_exact : atIdx q11EdgeS005G030082F02AtanReduced = q11EdgeS005G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G030082F02AtanReduced = N3.frac (12053420822325000000000) (58212950234577068261461) := by simp only [q11EdgeS005G030082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (58212950234577068261461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 58212950234577068261461 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (58212950234577068261461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12053420822325000000000 : Int) * 8 < (3 : Int) * 58212950234577068261461 := by decide +kernel
  have hBridge25 : q11EdgeS005G030082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G030082F02AtanIndex]
theorem q11EdgeS005G030082F02AtanRatio_exact : (q11EdgeS005G030082F02AtanReduced - (q11EdgeS005G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082F02AtanReduced * ((q11EdgeS005G030082F02AtanIndex : Rat) / 4)) = q11EdgeS005G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G030082F02AtanReduced = N3.frac (12053420822325000000000) (58212950234577068261461) := by simp only [q11EdgeS005G030082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G030082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G030082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (232851800938308273045844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12053420822325000000000 : Int) * 4 - (1 : Int) * 58212950234577068261461) * (232851800938308273045844 : Int) = (-9999266945277068261461 : Int) * 58212950234577068261461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F02AtanReduced - ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9999266945277068261461) (232851800938308273045844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12053420822325000000000 : Int) * (1 : Int) * (58212950234577068261461 : Int) = (3013355205581250000000 : Int) * 58212950234577068261461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F02AtanReduced * ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3013355205581250000000) (58212950234577068261461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 58212950234577068261461 + (3013355205581250000000 : Int) * 1) * (58212950234577068261461 : Int) = (61226305440158318261461 : Int) * 1 * 58212950234577068261461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082F02AtanReduced * ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (61226305440158318261461) (58212950234577068261461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (232851800938308273045844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58212950234577068261461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (244905221760633273045844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61226305440158318261461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-9999266945277068261461 : Int) * 58212950234577068261461 * (244905221760633273045844 : Int) = (-9999266945277068261461 : Int) * 232851800938308273045844 * (61226305440158318261461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082F02AtanReduced - ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F02AtanReduced * ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9999266945277068261461) (244905221760633273045844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082F02AtanRatio = N3.frac (-9999266945277068261461) (244905221760633273045844) := by simp only [q11EdgeS005G030082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (244905221760633273045844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (244905221760633273045844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-9999266945277068261461 : Int) * 244905221760633273045844 = (-9999266945277068261461 : Int) * 244905221760633273045844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082F02AtanReduced - ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F02AtanReduced * ((q11EdgeS005G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082F02AtanDown_exact : rdn q11EdgeS005G030082F02AtanRatio = q11EdgeS005G030082F02AtanDown := by
  have hBridge1 : q11EdgeS005G030082F02AtanRatio = N3.frac (-9999266945277068261461) (244905221760633273045844) := by simp only [q11EdgeS005G030082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (244905221760633273045844 : Nat) := by decide +kernel
  have hInt3 : (-44892102327 : Int) * 244905221760633273045844 ≤ (-9999266945277068261461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9999266945277068261461 : Int) * 1099511627776 < ((-44892102327 : Int)+1) * 244905221760633273045844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082F02AtanRatio) = N3.frac (-44892102327) 1099511627776 := root129_rdn_cert (-44892102327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44892102327 : Int) * 1099511627776 = (-44892102327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082F02AtanRatio) = q11EdgeS005G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082F02AtanUp_exact : rup q11EdgeS005G030082F02AtanRatio = q11EdgeS005G030082F02AtanUp := by
  have hBridge1 : q11EdgeS005G030082F02AtanRatio = N3.frac (-9999266945277068261461) (244905221760633273045844) := by simp only [q11EdgeS005G030082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (244905221760633273045844 : Nat) := by decide +kernel
  have hInt3 : ((-44892102326 : Int)-1) * 244905221760633273045844 < (-9999266945277068261461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9999266945277068261461 : Int) * 1099511627776 ≤ (-44892102326 : Int) * 244905221760633273045844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082F02AtanRatio) = N3.frac (-44892102326) 1099511627776 := root129_rup_cert (-44892102326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F02AtanUp = N3.frac (-22446051163) (549755813888) := by simp only [q11EdgeS005G030082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44892102326 : Int) * 549755813888 = (-22446051163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082F02AtanRatio) = q11EdgeS005G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082F02AtanH0 : Rat := ((993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G030082F02AtanH1 : Rat := ((821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G030082F02AtanH2 : Rat := ((135885438637184490595039212550347537264483004002702735229362468050231350157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G030082F02AtanH3 : Rat := ((16055702119482862858196588644769209976774769540711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G030082F02AtanH4 : Rat := ((13280046308098880372433575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F02AtanP1 : Rat := ((2015300851337838814929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082F02AtanP2 : Rat := ((4061437521403017903568625474030631113275041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082F02AtanP3 : Rat := ((8185018494538943934169057496660003712822216804714686811473887089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082F02AtanP4 : Rat := ((16495274740260289511539174027845682515126252168220606910729320027089336392976913551681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082F02AtanP5 : Rat := ((33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082F02AtanP6 : Rat := ((66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082F02AtanH6_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 6 0 = q11EdgeS005G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082F02AtanH5_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 5 1 = q11EdgeS005G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2015300851337838814929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH6)) = q11EdgeS005G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 5 0 q11EdgeS005G030082F02AtanH6 q11EdgeS005G030082F02AtanH5 q11EdgeS005G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_195be87297a5a76a : q11EdgeS005G030082F02AtanH4 = N3.frac (13280046308098880372433575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanH4_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 4 2 = q11EdgeS005G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH4 = N3.frac (13280046308098880372433575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195be87297a5a76a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2015300851337838814929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2015300851337838814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH5) = N3.frac (-2015300851337838814929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2015300851337838814929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280046308098880372433575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH5)) = N3.frac (13280046308098880372433575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280046308098880372433575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280046308098880372433575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH5)) = q11EdgeS005G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 4 1 q11EdgeS005G030082F02AtanH5 q11EdgeS005G030082F02AtanH4 q11EdgeS005G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14bcf03dfcd437d1 : q11EdgeS005G030082F02AtanH3 = N3.frac (16055702119482862858196588644769209976774769540711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanH3_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 3 3 = q11EdgeS005G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH3 = N3.frac (16055702119482862858196588644769209976774769540711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14bcf03dfcd437d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH4 = N3.frac (13280046308098880372433575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195be87297a5a76a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2015300851337838814929 : Int) * (13280046308098880372433575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2973698736724177434849216444271891348641204575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH4) = N3.frac (-2973698736724177434849216444271891348641204575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2973698736724177434849216444271891348641204575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16055702119482862858196588644769209976774769540711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH4)) = N3.frac (16055702119482862858196588644769209976774769540711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16055702119482862858196588644769209976774769540711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16055702119482862858196588644769209976774769540711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH4)) = q11EdgeS005G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 3 2 q11EdgeS005G030082F02AtanH4 q11EdgeS005G030082F02AtanH3 q11EdgeS005G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2da6c98c4bb8b4d5 : q11EdgeS005G030082F02AtanH2 = N3.frac (135885438637184490595039212550347537264483004002702735229362468050231350157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanH2_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 2 4 = q11EdgeS005G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH2 = N3.frac (135885438637184490595039212550347537264483004002702735229362468050231350157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2da6c98c4bb8b4d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH3 = N3.frac (16055702119482862858196588644769209976774769540711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14bcf03dfcd437d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2015300851337838814929 : Int) * (16055702119482862858196588644769209976774769540711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-32357070150220556574939001371437690846651211343984909200241889860074519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH3) = N3.frac (-32357070150220556574939001371437690846651211343984909200241889860074519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-32357070150220556574939001371437690846651211343984909200241889860074519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135885438637184490595039212550347537264483004002702735229362468050231350157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH3)) = N3.frac (135885438637184490595039212550347537264483004002702735229362468050231350157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135885438637184490595039212550347537264483004002702735229362468050231350157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135885438637184490595039212550347537264483004002702735229362468050231350157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH3)) = q11EdgeS005G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 2 3 q11EdgeS005G030082F02AtanH3 q11EdgeS005G030082F02AtanH2 q11EdgeS005G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45cb84e9898913bc : q11EdgeS005G030082F02AtanH1 = N3.frac (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanH1_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 1 5 = q11EdgeS005G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH1 = N3.frac (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45cb84e9898913bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH2 = N3.frac (135885438637184490595039212550347537264483004002702735229362468050231350157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2da6c98c4bb8b4d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2015300851337838814929 : Int) * (135885438637184490595039212550347537264483004002702735229362468050231350157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-273850040169933559695477778526851865809161565778209833121896917632046225928561868188324518093853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH2) = N3.frac (-273850040169933559695477778526851865809161565778209833121896917632046225928561868188324518093853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-273850040169933559695477778526851865809161565778209833121896917632046225928561868188324518093853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH2)) = N3.frac (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH2)) = q11EdgeS005G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 1 4 q11EdgeS005G030082F02AtanH2 q11EdgeS005G030082F02AtanH1 q11EdgeS005G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee2b9827eae84ba7 : q11EdgeS005G030082F02AtanH0 = N3.frac (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanH0_exact : hsum (-q11EdgeS005G030082F02AtanDown ^ 2) 0 6 = q11EdgeS005G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge8 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (-2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F02AtanH0 = N3.frac (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee2b9827eae84ba7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F02AtanH1 = N3.frac (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45cb84e9898913bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2015300851337838814929 : Int) * (821533458709040581042996923539697008524613756409976686930245328258658455747760926154275429916300201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-551879026246282911494756997239356325668350806329004881417893863021160152857650734565482723678627515505451968188681500243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH1) = N3.frac (-551879026246282911494756997239356325668350806329004881417893863021160152857650734565482723678627515505451968188681500243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-551879026246282911494756997239356325668350806329004881417893863021160152857650734565482723678627515505451968188681500243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH1)) = N3.frac (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F02AtanDown ^ 2)) * q11EdgeS005G030082F02AtanH1)) = q11EdgeS005G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F02AtanDown ^ 2) 0 5 q11EdgeS005G030082F02AtanH1 q11EdgeS005G030082F02AtanH0 q11EdgeS005G030082F02AtanH1_exact hBridge33
theorem q11EdgeS005G030082F02AtanP0_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23a744460d2530e8 : q11EdgeS005G030082F02AtanP1 = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP1_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP1 = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a744460d2530e8
  have hBridge2 : q11EdgeS005G030082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP0 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2015300851337838814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2015300851337838814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP0 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 0 q11EdgeS005G030082F02AtanP0 q11EdgeS005G030082F02AtanP1 q11EdgeS005G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4313d1776f1c8fcf : q11EdgeS005G030082F02AtanP2 = N3.frac (4061437521403017903568625474030631113275041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP2_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP2 = N3.frac (4061437521403017903568625474030631113275041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4313d1776f1c8fcf
  have hBridge2 : q11EdgeS005G030082F02AtanP1 = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a744460d2530e8
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2015300851337838814929 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4061437521403017903568625474030631113275041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP1 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (4061437521403017903568625474030631113275041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4061437521403017903568625474030631113275041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4061437521403017903568625474030631113275041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP1 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 1 q11EdgeS005G030082F02AtanP1 q11EdgeS005G030082F02AtanP2 q11EdgeS005G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b819000f014d335 : q11EdgeS005G030082F02AtanP3 = N3.frac (8185018494538943934169057496660003712822216804714686811473887089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP3_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP3 = N3.frac (8185018494538943934169057496660003712822216804714686811473887089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b819000f014d335
  have hBridge2 : q11EdgeS005G030082F02AtanP2 = N3.frac (4061437521403017903568625474030631113275041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4313d1776f1c8fcf
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4061437521403017903568625474030631113275041 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8185018494538943934169057496660003712822216804714686811473887089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP2 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (8185018494538943934169057496660003712822216804714686811473887089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8185018494538943934169057496660003712822216804714686811473887089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8185018494538943934169057496660003712822216804714686811473887089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP2 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 2 q11EdgeS005G030082F02AtanP2 q11EdgeS005G030082F02AtanP3 q11EdgeS005G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b423974a8667a236 : q11EdgeS005G030082F02AtanP4 = N3.frac (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP4_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP4 = N3.frac (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b423974a8667a236
  have hBridge2 : q11EdgeS005G030082F02AtanP3 = N3.frac (8185018494538943934169057496660003712822216804714686811473887089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b819000f014d335
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8185018494538943934169057496660003712822216804714686811473887089 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP3 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP3 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 3 q11EdgeS005G030082F02AtanP3 q11EdgeS005G030082F02AtanP4 q11EdgeS005G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96de97c8dd2455b1 : q11EdgeS005G030082F02AtanP5 = N3.frac (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP5_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP5 = N3.frac (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96de97c8dd2455b1
  have hBridge2 : q11EdgeS005G030082F02AtanP4 = N3.frac (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b423974a8667a236
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16495274740260289511539174027845682515126252168220606910729320027089336392976913551681 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP4 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP4 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 4 q11EdgeS005G030082F02AtanP4 q11EdgeS005G030082F02AtanP5 q11EdgeS005G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa17ea90d44a5286 : q11EdgeS005G030082F02AtanP6 = N3.frac (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanP6_exact : (q11EdgeS005G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G030082F02AtanP6 = N3.frac (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa17ea90d44a5286
  have hBridge2 : q11EdgeS005G030082F02AtanP5 = N3.frac (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96de97c8dd2455b1
  have hBridge3 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44892102327 : Int) * (-44892102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2015300851337838814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F02AtanDown ^ 2) = (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanDown) := pow_two q11EdgeS005G030082F02AtanDown
  have hBridge10 : (q11EdgeS005G030082F02AtanDown ^ 2) = N3.frac (2015300851337838814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33242941227098109484289076231731344493736637394855013412258146274602423858837491888272503693286989435845649 : Int) * (2015300851337838814929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F02AtanP5 * (q11EdgeS005G030082F02AtanDown ^ 2)) = N3.frac (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F02AtanP5 * (q11EdgeS005G030082F02AtanDown ^ 2)) = q11EdgeS005G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F02AtanDown ^ 2) 5 q11EdgeS005G030082F02AtanP5 q11EdgeS005G030082F02AtanP6 q11EdgeS005G030082F02AtanP5_exact hBridge19
def q11EdgeS005G030082F02AtanSeries : QI := ⟨((-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287 : Rat) / (5005 * 2 ^ 520)), ((-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G030082F02AtanShifted : QI := ⟨((334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961 : Rat) / (477313995361328125 * 2 ^ 520)), ((334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082F02AtanPositive : QI := ⟨((2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082F02AtanValue : QI := ⟨((1502619119449 : Rat) / 1099511627776), ((1502619119451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee001e2d83f12b56 : q11EdgeS005G030082F02AtanSeries.lo = N3.frac (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5543bbdc2f0e3d29 : q11EdgeS005G030082F02AtanSeries.hi = N3.frac (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanSeries_exact : atser q11EdgeS005G030082F02AtanRatio = q11EdgeS005G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082F02AtanRatio q11EdgeS005G030082F02AtanDown q11EdgeS005G030082F02AtanUp q11EdgeS005G030082F02AtanH0 q11EdgeS005G030082F02AtanP6 q11EdgeS005G030082F02AtanSeries
    q11EdgeS005G030082F02AtanDown_exact q11EdgeS005G030082F02AtanUp_exact q11EdgeS005G030082F02AtanH0_exact q11EdgeS005G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02AtanDown = N3.frac (-44892102327) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F02AtanUp = N3.frac (-22446051163) (549755813888) := by simp only [q11EdgeS005G030082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F02AtanH0 = N3.frac (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee2b9827eae84ba7
  have hBridge7 : q11EdgeS005G030082F02AtanP6 = N3.frac (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa17ea90d44a5286
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-44892102327 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-44892102327 : Int) * (993614324037213524106034124223920215291268379432922047558385958405128174323626209197847978289174437587317269241319103449517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-44605435908251525280116365102814055765939490199122198791605422951682979723286921797008900029547693248522521848195506848515615842726059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) = N3.frac (-44605435908251525280116365102814055765939490199122198791605422951682979723286921797008900029547693248522521848195506848515615842726059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G030082F02AtanDown) = N3.frac (44892102327) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44892102327) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44892102327 : Int) * (66994527755944560173096168829600568619789867921397566591847459591860437148615920360241787056110545918043598538047535331120893921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) = N3.frac (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat)) = N3.frac (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-44605435908251525280116365102814055765939490199122198791605422951682979723286921797008900029547693248522521848195506848515615842726059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) - (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat))) = N3.frac (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-44605435908251525280116365102814055765939490199122198791605422951682979723286921797008900029547693248522521848195506848515615842726059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3007525195368904877829642043510096553016991907965194352290012799972796400778618003233257006984258717976645381217337558874826997509244254167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-701020621140460220962605474023209242367813001043128314321612820890208084598166468622800056117073504511139642428375701803981551847081211098070915061317346870697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) + (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat))) = N3.frac (-701020621140460220962605474023209242367813001043128314321612820890208084598166468622800056117073504511139642428375701803981551847081211098070915061317346870697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-22446051163 : Int) * 1099511627776 - (-44892102327 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G030082F02AtanUp - q11EdgeS005G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-701020621140460220962605474023209242367813001043128314321612820890208084598166468622800056117073504511139642428375701803981551847081211098070915061317346870697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) + (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F02AtanUp - q11EdgeS005G030082F02AtanDown)) = N3.frac (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G030082F02AtanSeries.lo = N3.frac (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee001e2d83f12b56
  have hBridge53 : q11EdgeS005G030082F02AtanSeries.hi = N3.frac (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5543bbdc2f0e3d29
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) - (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat))) = q11EdgeS005G030082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G030082F02AtanDown * q11EdgeS005G030082F02AtanH0) + (((-q11EdgeS005G030082F02AtanDown) * q11EdgeS005G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F02AtanUp - q11EdgeS005G030082F02AtanDown)) = q11EdgeS005G030082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2398e883debdc7a9 : q11EdgeS005G030082F02AtanShifted.lo = N3.frac (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a36063cd3a38d02c : q11EdgeS005G030082F02AtanShifted.hi = N3.frac (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanShifted_exact : atanS q11EdgeS005G030082F02AtanReduced = q11EdgeS005G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082F02AtanReduced q11EdgeS005G030082F02AtanRatio q11EdgeS005G030082F02AtanIndex q11EdgeS005G030082F02AtanSeries q11EdgeS005G030082F02AtanShifted
    q11EdgeS005G030082F02AtanIndex_exact q11EdgeS005G030082F02AtanRatio_exact q11EdgeS005G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F02AtanSeries.lo = N3.frac (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee001e2d83f12b56
  have hBridge9 : q11EdgeS005G030082F02AtanSeries.hi = N3.frac (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5543bbdc2f0e3d29
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-701020621140460223278399874457265998296637374545902660144696590023407735861476324601853284716609367000747537806254914645998495384431131431687703143435422579287 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G030082F02AtanSeries.lo) = N3.frac (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-701020621124835869468273932905144348232698203682856580617574640280158004015241483070007129188371372465306865112720768013718911699489493979796077193359364539817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G030082F02AtanSeries.hi) = N3.frac (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082F02AtanShifted.lo = N3.frac (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2398e883debdc7a9
  have hBridge21 : q11EdgeS005G030082F02AtanShifted.hi = N3.frac (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36063cd3a38d02c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G030082F02AtanSeries.lo) = q11EdgeS005G030082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G030082F02AtanSeries.hi) = q11EdgeS005G030082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49da11c7163976e4 : q11EdgeS005G030082F02AtanPositive.lo = N3.frac (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32666f6ae7f6e0cc : q11EdgeS005G030082F02AtanPositive.hi = N3.frac (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F02AtanPositive_exact : atanP q11EdgeS005G030082F02AtanMagnitude = q11EdgeS005G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082F02AtanMagnitude q11EdgeS005G030082F02AtanReduced q11EdgeS005G030082F02AtanShifted q11EdgeS005G030082F02AtanPositive
    q11EdgeS005G030082F02AtanReduced_exact q11EdgeS005G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02AtanMagnitude = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12053420822325000000000 < (58212950234577068261461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082F02AtanShifted.lo = N3.frac (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2398e883debdc7a9
  have hBridge24 : q11EdgeS005G030082F02AtanShifted.hi = N3.frac (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36063cd3a38d02c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (334501846770930956891529769636257967291886645853195203006077080972799933790639576036741364895298317404406092770548790033602667246222578279413104145311895400384946810494674087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F02AtanShifted.hi) = N3.frac (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (334501846769440902394336981145860003607096646428980987481446012416923490364483138053698667068803789294253458751169677152901511419324385001446850721619703337839939771272239961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F02AtanShifted.lo) = N3.frac (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082F02AtanPositive.lo = N3.frac (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49da11c7163976e4
  have hBridge46 : q11EdgeS005G030082F02AtanPositive.hi = N3.frac (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32666f6ae7f6e0cc
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F02AtanShifted.hi) = q11EdgeS005G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F02AtanShifted.lo) = q11EdgeS005G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082F02AtanValue_exact : atanI q11EdgeS005G030082F02AtanArgument = q11EdgeS005G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082F02AtanArgument q11EdgeS005G030082F02AtanMagnitude q11EdgeS005G030082F02AtanPositive q11EdgeS005G030082F02AtanValue
    q11EdgeS005G030082F02AtanMagnitude_exact q11EdgeS005G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02AtanArgument = N3.frac (58212950234577068261461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12053420822325000000000 ≤ (58212950234577068261461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F02AtanPositive.lo = N3.frac (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49da11c7163976e4
  have hBridge10 : q11EdgeS005G030082F02AtanPositive.hi = N3.frac (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32666f6ae7f6e0cc
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1502619119449 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 978422844617738095930600768352732186116730074315766788462944528736439270973657122915325112669583600327927026764476938836918628461875781107013442327681207830328577462766665728 rfl
  have hInt13 : (2238984039724679813105466744571008527922494777917018858981454288657490861118771718697548184849133610538557999006990442678645023360414321210265092741200876171113377604188216153 : Int) * 1099511627776 < ((1502619119449 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 659909154634280910011000674909481189567699269728787138673442800995675694126882491803751568539531430326091758641366876703194608439339858116177485730801480169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G030082F02AtanPositive.lo) = N3.frac (1502619119449) 1099511627776 := root129_rdn_cert (1502619119449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1502619119451 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 978423100055936602230421280576404142463511272934342501900952220298876544199287317220062970190099685715419669687351125822573999687459627206857200917081058179257458715938258943 rfl
  have hInt17 : (2238984039726169867610851193057666586636992784557544141384507503933590074180610093329251457501130836722306016432415130712616273114341733565931912349399146429774339283703063719 : Int) * 1099511627776 ≤ (1502619119451 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 659908899196082403711180162685809233220918071110211425235435109433238420901252297499013711019015344938599115718492689717539237213756012016333727141401629820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G030082F02AtanPositive.hi) = N3.frac (1502619119451) 1099511627776 := root129_rup_cert (1502619119451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G030082F02AtanValue.lo = N3.frac (1502619119449) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G030082F02AtanValue.hi = N3.frac (1502619119451) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1502619119449 : Int) * 1099511627776 = (1502619119449 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G030082F02AtanPositive.lo) = q11EdgeS005G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1502619119451 : Int) * 1099511627776 = (1502619119451 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G030082F02AtanPositive.hi) = q11EdgeS005G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G030082F02 : EV := ⟨⟨((146766803771 : Rat) / 274877906944), ((293533607545 : Rat) / 549755813888)⟩, ⟨((1024504900467 : Rat) / 1099511627776), ((2049009800937 : Rat) / 2199023255552)⟩, ⟨((1502619119449 : Rat) / 1099511627776), ((1502619119451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082F02AtU_exact : edge q11EdgeS005G030082F02U q11EdgeS005G030082Y = q11EdgeS005G030082F02 := by
  refine q11Edge082_exact q11EdgeS005G030082F02U q11EdgeS005G030082Y q11EdgeS005G030082F02LogArgument q11EdgeS005G030082F02AtanArgument q11EdgeS005G030082F02LogValue q11EdgeS005G030082F02AtanValue q11EdgeS005G030082F02
    q11EdgeS005G030082F02LogArgument_exact q11EdgeS005G030082F02AtanArgument_exact q11EdgeS005G030082F02LogValue_exact q11EdgeS005G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F02U = N3.frac (58212950234577068261461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (23413567211923171445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 23413567211923171445000 ≤ (58212950234577068261461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082F02LogValue.lo = N3.frac (1024504900467) (549755813888) := by simp only [q11EdgeS005G030082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082F02LogValue.hi = N3.frac (2049009800937) (1099511627776) := by simp only [q11EdgeS005G030082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1024504900467 : Int) * (1099511627776 : Int) = (1024504900467 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) = N3.frac (1024504900467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2049009800937 : Int) * (2199023255552 : Int) = (2049009800937 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) = N3.frac (2049009800937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082F02AtanValue.lo = N3.frac (1502619119449) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082F02AtanValue.hi = N3.frac (1502619119451) (1099511627776) := by simp only [q11EdgeS005G030082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1024504900467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-75006727309 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (-75006727309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58212950234577068261461 : Int) * (-75006727309 : Int) * (25743489397224428190944272056320000 : Int) = (-4366362884097309742032083940938449 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (-4366362884097309742032083940938449) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (1502619119449 : Int) * (80448404366326338096700850176 : Int) = (56599064319969478065309140625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.lo) = N3.frac (56599064319969478065309140625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4366362884097309742032083940938449 : Int) * 80448404366326338096700850176 + (56599064319969478065309140625 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (13745337698292923238866841059061551 : Int) * 25743489397224428190944272056320000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.lo)) = N3.frac (13745337698292923238866841059061551) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2049009800937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-150013454615 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (-150013454615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (58212950234577068261461 : Int) * (-150013454615 : Int) * (10297395758889771276377708822528000 : Int) = (-1746545153603996126672087335418503 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (-1746545153603996126672087335418503) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (1502619119451 : Int) * (80448404366326338096700850176 : Int) = (56599064320044811945448671875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.hi) = N3.frac (56599064320044811945448671875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1746545153603996126672087335418503 : Int) * 80448404366326338096700850176 + (56599064320044811945448671875 : Int) * 10297395758889771276377708822528000) * (10297395758889771276377708822528000 : Int) = (5498135079361739802345342664581497 : Int) * 10297395758889771276377708822528000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.hi)) = N3.frac (5498135079361739802345342664581497) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt79 : (587067215084 : Int) * 25743489397224428190944272056320000 ≤ (13745337698292923238866841059061551 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13745337698292923238866841059061551 : Int) * 1099511627776 < ((587067215084 : Int)+1) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.lo))) = N3.frac (587067215084) 1099511627776 := root129_rdn_cert (587067215084 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10297395758889771276377708822528000 : Nat) := by decide +kernel
  have hInt83 : ((587067215090 : Int)-1) * 10297395758889771276377708822528000 < (5498135079361739802345342664581497 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5498135079361739802345342664581497 : Int) * 1099511627776 ≤ (587067215090 : Int) * 10297395758889771276377708822528000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.hi))) = N3.frac (587067215090) 1099511627776 := root129_rup_cert (587067215090 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082F02.g.lo = N3.frac (146766803771) (274877906944) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (587067215084 : Int) * 274877906944 = (146766803771 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.lo))) = q11EdgeS005G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082F02.g.hi = N3.frac (293533607545) (549755813888) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (587067215090 : Int) * 549755813888 = (293533607545 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F02AtanValue.hi))) = q11EdgeS005G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082F02.l.lo = N3.frac (1024504900467) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1024504900467 : Int) * 1099511627776 = (1024504900467 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.lo) = q11EdgeS005G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082F02.l.hi = N3.frac (2049009800937) (2199023255552) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2049009800937 : Int) * 2199023255552 = (2049009800937 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F02LogValue.hi) = q11EdgeS005G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082F02.a.lo = N3.frac (1502619119449) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1502619119449 : Int) * 1099511627776 = (1502619119449 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082F02AtanValue.lo = q11EdgeS005G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082F02.a.hi = N3.frac (1502619119451) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1502619119451 : Int) * 1099511627776 = (1502619119451 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082F02AtanValue.hi = q11EdgeS005G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082F02_exact : edge (q11EdgeS005G030082X + frequencyEdge 2) q11EdgeS005G030082Y = q11EdgeS005G030082F02 := by
  rw [q11EdgeS005G030082F02U_exact]
  exact q11EdgeS005G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
