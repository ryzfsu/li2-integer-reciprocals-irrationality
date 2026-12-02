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

def q11EdgeS005G030082P00U : Rat := ((-6174359598211653212289 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082P00LogArgument : Rat := ((183407669968086246907938659481916252500619521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082P00AtanArgument : Rat := ((-2058119866070551070763 : Rat) / 4017806940775000000000)
theorem q11EdgeS005G030082P00U_exact : q11EdgeS005G030082X - pinnedEdge 0 = q11EdgeS005G030082P00U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (8 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-6174359598211653212289 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 0) = N3.frac (-6174359598211653212289) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P00U = N3.frac (-6174359598211653212289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6174359598211653212289 : Int) * 23413567211923171445000 = (-6174359598211653212289 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 0) = q11EdgeS005G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P00LogArgument_exact : q11EdgeS005G030082P00U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P00LogArgument := by
  have hBridge1 : q11EdgeS005G030082P00U = N3.frac (-6174359598211653212289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6174359598211653212289 : Int) * (-6174359598211653212289 : Int) * (548195129587243791871419225306863388025000000 : Int) = (38122716448028367689533034481916252500619521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00U * q11EdgeS005G030082P00U) = N3.frac (38122716448028367689533034481916252500619521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00U ^ 2) = (q11EdgeS005G030082P00U * q11EdgeS005G030082P00U) := pow_two q11EdgeS005G030082P00U
  have hBridge8 : (q11EdgeS005G030082P00U ^ 2) = N3.frac (38122716448028367689533034481916252500619521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((38122716448028367689533034481916252500619521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P00U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P00LogArgument = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 = (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P00U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P00AtanArgument_exact : q11EdgeS005G030082P00U / q11EdgeS005G030082Y = q11EdgeS005G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P00U = N3.frac (-6174359598211653212289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6174359598211653212289 : Int) * 4682713442384634289 * (4017806940775000000000 : Int) = (-2058119866070551070763 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00U / q11EdgeS005G030082Y) = N3.frac (-2058119866070551070763) (4017806940775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P00AtanArgument = N3.frac (-2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2058119866070551070763 : Int) * 4017806940775000000000 = (-2058119866070551070763 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P00U / q11EdgeS005G030082Y) = q11EdgeS005G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P00LogK : Int := -1
def q11EdgeS005G030082P00LogDown : Rat := ((183929822493 : Rat) / 274877906944)
def q11EdgeS005G030082P00LogUp : Rat := ((735719289973 : Rat) / 1099511627776)
def q11EdgeS005G030082P00LogY : Rat := ((-90948084451 : Rat) / 458807729437)
theorem q11EdgeS005G030082P00LogK_exact : logRed q11EdgeS005G030082P00LogArgument = q11EdgeS005G030082P00LogK := by
  have hBridge1 : q11EdgeS005G030082P00LogArgument = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-189860800388910970491774968142461212599037119 : Int) * 183407669968086246907938659481916252500619521 + (63521044128620386577968966494139189592930863 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P00LogArgument.num = (183407669968086246907938659481916252500619521 : Int) ∧ q11EdgeS005G030082P00LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-189860800388910970491774968142461212599037119) (63521044128620386577968966494139189592930863) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 183407669968086246907938659481916252500619521 := by decide +kernel
  have hInt6 : (183407669968086246907938659481916252500619521 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 183407669968086246907938659481916252500619521 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (183407669968086246907938659481916252500619521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P00LogArgument / pow2z (-1 : Int)) = N3.frac (183407669968086246907938659481916252500619521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (274097564793621895935709612653431694012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (183407669968086246907938659481916252500619521 : Int) * 3 ≤ (4 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (274097564793621895935709612653431694012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 274097564793621895935709612653431694012500000 ≤ (183407669968086246907938659481916252500619521 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (147 : Int) - 148 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 183407669968086246907938659481916252500619521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G030082P00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G030082P00LogDown_exact : rdn (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK) = q11EdgeS005G030082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G030082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G030082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G030082P00LogArgument = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (183407669968086246907938659481916252500619521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK) = N3.frac (183407669968086246907938659481916252500619521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt18 : (735719289972 : Int) * 274097564793621895935709612653431694012500000 ≤ (183407669968086246907938659481916252500619521 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (183407669968086246907938659481916252500619521 : Int) * 1099511627776 < ((735719289972 : Int)+1) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK)) = N3.frac (735719289972) 1099511627776 := root129_rdn_cert (735719289972 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P00LogDown = N3.frac (183929822493) (274877906944) := by simp only [q11EdgeS005G030082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (735719289972 : Int) * 274877906944 = (183929822493 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK)) = q11EdgeS005G030082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G030082P00LogUp_exact : rup (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK) = q11EdgeS005G030082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G030082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G030082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G030082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G030082P00LogArgument = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274097564793621895935709612653431694012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (183407669968086246907938659481916252500619521 : Int) * 2 * (274097564793621895935709612653431694012500000 : Int) = (183407669968086246907938659481916252500619521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK) = N3.frac (183407669968086246907938659481916252500619521) (274097564793621895935709612653431694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (274097564793621895935709612653431694012500000 : Nat) := by decide +kernel
  have hInt25 : ((735719289973 : Int)-1) * 274097564793621895935709612653431694012500000 < (183407669968086246907938659481916252500619521 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (183407669968086246907938659481916252500619521 : Int) * 1099511627776 ≤ (735719289973 : Int) * 274097564793621895935709612653431694012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK)) = N3.frac (735719289973) 1099511627776 := root129_rup_cert (735719289973 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G030082P00LogUp = N3.frac (735719289973) (1099511627776) := by simp only [q11EdgeS005G030082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (735719289973 : Int) * 1099511627776 = (735719289973 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G030082P00LogArgument / pow2z q11EdgeS005G030082P00LogK)) = q11EdgeS005G030082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G030082P00LogY_exact : logCoordinate q11EdgeS005G030082P00LogDown = q11EdgeS005G030082P00LogY := by
  have hBridge1 : q11EdgeS005G030082P00LogDown = N3.frac (183929822493) (274877906944) := by simp only [q11EdgeS005G030082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((183929822493 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-90948084451 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P00LogDown - (1 : Rat)) = N3.frac (-90948084451) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((183929822493 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458807729437 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P00LogDown + (1 : Rat)) = N3.frac (458807729437) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-90948084451 : Int) * 274877906944 * (458807729437 : Int) = (-90948084451 : Int) * 274877906944 * (458807729437 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P00LogDown - (1 : Rat)) / (q11EdgeS005G030082P00LogDown + (1 : Rat))) = N3.frac (-90948084451) (458807729437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P00LogDown = ((q11EdgeS005G030082P00LogDown - (1 : Rat)) / (q11EdgeS005G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P00LogDown = N3.frac (-90948084451) (458807729437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-90948084451 : Int) * 458807729437 = (-90948084451 : Int) * 458807729437 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P00LogDown = q11EdgeS005G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P00LogH0 : Rat := ((207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436 : Rat) / 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255)
def q11EdgeS005G030082P00LogH1 : Rat := ((331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781 : Rat) / 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895)
def q11EdgeS005G030082P00LogH2 : Rat := ((950199642279260530714564124035875475258042359053669954503045467874016416 : Rat) / 4617315528562906385006033234034287037953305731336118197615246027657898455)
def q11EdgeS005G030082P00LogH3 : Rat := ((4525286409037717620437548568598231285110079280415 : Rat) / 30708325661298782291166421034010625877736302123973)
def q11EdgeS005G030082P00LogH4 : Rat := ((2389993845090245411449268 : Rat) / 20839948726522404237359931)
def q11EdgeS005G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P00LogP1 : Rat := ((8271554065306227971401 : Rat) / 210504532591135396336969)
def q11EdgeS005G030082P00LogP2 : Rat := ((68418606655283986668411066160598371673902801 : Rat) / 44312158241412384258537404089481422622996106961)
def q11EdgeS005G030082P00LogP3 : Rat := ((565928204022102004778631934326708853289991205060439140442681794201 : Rat) / 9327910158712942191931380270776337450410718649163875146697466722541209)
def q11EdgeS005G030082P00LogP4 : Rat := ((4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601 : Rat) / 1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521)
def q11EdgeS005G030082P00LogP5 : Rat := ((38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001 : Rat) / 413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849)
def q11EdgeS005G030082P00LogP6 : Rat := ((320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401 : Rat) / 87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681)
theorem q11EdgeS005G030082P00LogH6_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 6 0 = q11EdgeS005G030082P00LogH6 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P00LogH5_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 5 1 = q11EdgeS005G030082P00LogH5 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210504532591135396336969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH6)) = q11EdgeS005G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 5 0 q11EdgeS005G030082P00LogH6 q11EdgeS005G030082P00LogH5 q11EdgeS005G030082P00LogH6_exact hBridge32
theorem q11EdgeS005G030082P00LogH4_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 4 2 = q11EdgeS005G030082P00LogH4 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH4 = N3.frac (2389993845090245411449268) (20839948726522404237359931) := by simp only [q11EdgeS005G030082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2315549858502489359706659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (1 : Int) * (2315549858502489359706659 : Int) = (8271554065306227971401 : Int) * 210504532591135396336969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH5) = N3.frac (8271554065306227971401) (2315549858502489359706659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2315549858502489359706659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20839948726522404237359931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2315549858502489359706659 + (8271554065306227971401 : Int) * 9) * (20839948726522404237359931 : Int) = (2389993845090245411449268 : Int) * 9 * 2315549858502489359706659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH5)) = N3.frac (2389993845090245411449268) (20839948726522404237359931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20839948726522404237359931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20839948726522404237359931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2389993845090245411449268 : Int) * 20839948726522404237359931 = (2389993845090245411449268 : Int) * 20839948726522404237359931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH5)) = q11EdgeS005G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 4 1 q11EdgeS005G030082P00LogH5 q11EdgeS005G030082P00LogH4 q11EdgeS005G030082P00LogH5_exact hBridge32
theorem q11EdgeS005G030082P00LogH3_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 3 3 = q11EdgeS005G030082P00LogH3 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH3 = N3.frac (4525286409037717620437548568598231285110079280415) (30708325661298782291166421034010625877736302123973) := by simp only [q11EdgeS005G030082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH4 = N3.frac (2389993845090245411449268) (20839948726522404237359931) := by simp only [q11EdgeS005G030082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20839948726522404237359931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4386903665899826041595203004858660839676614589139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (2389993845090245411449268 : Int) * (4386903665899826041595203004858660839676614589139 : Int) = (19768963305413082691763651962795777919066384468 : Int) * 210504532591135396336969 * 20839948726522404237359931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH4) = N3.frac (19768963305413082691763651962795777919066384468) (4386903665899826041595203004858660839676614589139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4386903665899826041595203004858660839676614589139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30708325661298782291166421034010625877736302123973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4386903665899826041595203004858660839676614589139 + (19768963305413082691763651962795777919066384468 : Int) * 7) * (30708325661298782291166421034010625877736302123973 : Int) = (4525286409037717620437548568598231285110079280415 : Int) * 7 * 4386903665899826041595203004858660839676614589139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH4)) = N3.frac (4525286409037717620437548568598231285110079280415) (30708325661298782291166421034010625877736302123973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30708325661298782291166421034010625877736302123973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30708325661298782291166421034010625877736302123973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4525286409037717620437548568598231285110079280415 : Int) * 30708325661298782291166421034010625877736302123973 = (4525286409037717620437548568598231285110079280415 : Int) * 30708325661298782291166421034010625877736302123973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH4)) = q11EdgeS005G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 3 2 q11EdgeS005G030082P00LogH4 q11EdgeS005G030082P00LogH3 q11EdgeS005G030082P00LogH4_exact hBridge32
theorem q11EdgeS005G030082P00LogH2_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 2 4 = q11EdgeS005G030082P00LogH2 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH2 = N3.frac (950199642279260530714564124035875475258042359053669954503045467874016416) (4617315528562906385006033234034287037953305731336118197615246027657898455) := by simp only [q11EdgeS005G030082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH3 = N3.frac (4525286409037717620437548568598231285110079280415) (30708325661298782291166421034010625877736302123973) := by simp only [q11EdgeS005G030082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30708325661298782291166421034010625877736302123973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (923463105712581277001206646806857407590661146267223639523049205531579691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (4525286409037717620437548568598231285110079280415 : Int) * (923463105712581277001206646806857407590661146267223639523049205531579691 : Int) = (5347307313335850742671495445803613533476242557289262995999252468487345 : Int) * 210504532591135396336969 * 30708325661298782291166421034010625877736302123973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH3) = N3.frac (5347307313335850742671495445803613533476242557289262995999252468487345) (923463105712581277001206646806857407590661146267223639523049205531579691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (923463105712581277001206646806857407590661146267223639523049205531579691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4617315528562906385006033234034287037953305731336118197615246027657898455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 923463105712581277001206646806857407590661146267223639523049205531579691 + (5347307313335850742671495445803613533476242557289262995999252468487345 : Int) * 5) * (4617315528562906385006033234034287037953305731336118197615246027657898455 : Int) = (950199642279260530714564124035875475258042359053669954503045467874016416 : Int) * 5 * 923463105712581277001206646806857407590661146267223639523049205531579691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH3)) = N3.frac (950199642279260530714564124035875475258042359053669954503045467874016416) (4617315528562906385006033234034287037953305731336118197615246027657898455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4617315528562906385006033234034287037953305731336118197615246027657898455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4617315528562906385006033234034287037953305731336118197615246027657898455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (950199642279260530714564124035875475258042359053669954503045467874016416 : Int) * 4617315528562906385006033234034287037953305731336118197615246027657898455 = (950199642279260530714564124035875475258042359053669954503045467874016416 : Int) * 4617315528562906385006033234034287037953305731336118197615246027657898455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH3)) = q11EdgeS005G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 2 3 q11EdgeS005G030082P00LogH3 q11EdgeS005G030082P00LogH2 q11EdgeS005G030082P00LogH3_exact hBridge32
theorem q11EdgeS005G030082P00LogH1_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 1 5 = q11EdgeS005G030082P00LogH1 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH1 = N3.frac (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781) (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895) := by simp only [q11EdgeS005G030082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH2 = N3.frac (950199642279260530714564124035875475258042359053669954503045467874016416) (4617315528562906385006033234034287037953305731336118197615246027657898455) := by simp only [q11EdgeS005G030082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4617315528562906385006033234034287037953305731336118197615246027657898455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (950199642279260530714564124035875475258042359053669954503045467874016416 : Int) * (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) = (7859627713947541016907244059127197617873905890707890343961564610924798972345058003309852518816 : Int) * 210504532591135396336969 * 4617315528562906385006033234034287037953305731336118197615246027657898455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH2) = N3.frac (7859627713947541016907244059127197617873905890707890343961564610924798972345058003309852518816) (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 + (7859627713947541016907244059127197617873905890707890343961564610924798972345058003309852518816 : Int) * 3) * (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) = (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781 : Int) * 3 * 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH2)) = N3.frac (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781) (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781 : Int) * 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 = (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781 : Int) * 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH2)) = q11EdgeS005G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 1 4 q11EdgeS005G030082P00LogH2 q11EdgeS005G030082P00LogH1 q11EdgeS005G030082P00LogH2_exact hBridge32
theorem q11EdgeS005G030082P00LogH0_exact : hsum (q11EdgeS005G030082P00LogY ^ 2) 0 6 = q11EdgeS005G030082P00LogH0 := by
  have hBridge1 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge8 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P00LogH0 = N3.frac (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436) (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255) := by simp only [q11EdgeS005G030082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P00LogH1 = N3.frac (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781) (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895) := by simp only [q11EdgeS005G030082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8271554065306227971401 : Int) * (331848243435922836392034582813333192523588512365815016270699631260818165473174609475999040679781 : Int) * (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) = (2744900687057138318785231451408908073067880530848357454854597611002021728201479160214367984814238471684956411666943181 : Int) * 210504532591135396336969 * 971965847165925886125382016262617984717143819425321377780214199949680099502488654418067564482895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH1) = N3.frac (2744900687057138318785231451408908073067880530848357454854597611002021728201479160214367984814238471684956411666943181) (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 + (2744900687057138318785231451408908073067880530848357454854597611002021728201479160214367984814238471684956411666943181 : Int) * 1) * (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) = (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436 : Int) * 1 * 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH1)) = N3.frac (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436) (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436 : Int) * 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 = (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436 : Int) * 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P00LogY ^ 2) * q11EdgeS005G030082P00LogH1)) = q11EdgeS005G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 0 5 q11EdgeS005G030082P00LogH1 q11EdgeS005G030082P00LogH0 q11EdgeS005G030082P00LogH1_exact hBridge32
theorem q11EdgeS005G030082P00LogP0_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P00LogP0 := by
  have hBridge1 : q11EdgeS005G030082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P00LogP1_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P00LogP1 := by
  have hBridge1 : q11EdgeS005G030082P00LogP1 = N3.frac (8271554065306227971401) (210504532591135396336969) := by simp only [q11EdgeS005G030082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8271554065306227971401 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 1 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP0 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8271554065306227971401 : Int) * 210504532591135396336969 = (8271554065306227971401 : Int) * 210504532591135396336969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP0 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 0 q11EdgeS005G030082P00LogP0 q11EdgeS005G030082P00LogP1 q11EdgeS005G030082P00LogP0_exact hBridge19
theorem q11EdgeS005G030082P00LogP2_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P00LogP2 := by
  have hBridge1 : q11EdgeS005G030082P00LogP2 = N3.frac (68418606655283986668411066160598371673902801) (44312158241412384258537404089481422622996106961) := by simp only [q11EdgeS005G030082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP1 = N3.frac (8271554065306227971401) (210504532591135396336969) := by simp only [q11EdgeS005G030082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44312158241412384258537404089481422622996106961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8271554065306227971401 : Int) * (8271554065306227971401 : Int) * (44312158241412384258537404089481422622996106961 : Int) = (68418606655283986668411066160598371673902801 : Int) * 210504532591135396336969 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP1 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (68418606655283986668411066160598371673902801) (44312158241412384258537404089481422622996106961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44312158241412384258537404089481422622996106961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44312158241412384258537404089481422622996106961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68418606655283986668411066160598371673902801 : Int) * 44312158241412384258537404089481422622996106961 = (68418606655283986668411066160598371673902801 : Int) * 44312158241412384258537404089481422622996106961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP1 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 1 q11EdgeS005G030082P00LogP1 q11EdgeS005G030082P00LogP2 q11EdgeS005G030082P00LogP1_exact hBridge19
theorem q11EdgeS005G030082P00LogP3_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P00LogP3 := by
  have hBridge1 : q11EdgeS005G030082P00LogP3 = N3.frac (565928204022102004778631934326708853289991205060439140442681794201) (9327910158712942191931380270776337450410718649163875146697466722541209) := by simp only [q11EdgeS005G030082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP2 = N3.frac (68418606655283986668411066160598371673902801) (44312158241412384258537404089481422622996106961) := by simp only [q11EdgeS005G030082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (44312158241412384258537404089481422622996106961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9327910158712942191931380270776337450410718649163875146697466722541209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68418606655283986668411066160598371673902801 : Int) * (8271554065306227971401 : Int) * (9327910158712942191931380270776337450410718649163875146697466722541209 : Int) = (565928204022102004778631934326708853289991205060439140442681794201 : Int) * 44312158241412384258537404089481422622996106961 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP2 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (565928204022102004778631934326708853289991205060439140442681794201) (9327910158712942191931380270776337450410718649163875146697466722541209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9327910158712942191931380270776337450410718649163875146697466722541209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9327910158712942191931380270776337450410718649163875146697466722541209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (565928204022102004778631934326708853289991205060439140442681794201 : Int) * 9327910158712942191931380270776337450410718649163875146697466722541209 = (565928204022102004778631934326708853289991205060439140442681794201 : Int) * 9327910158712942191931380270776337450410718649163875146697466722541209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP2 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 2 q11EdgeS005G030082P00LogP2 q11EdgeS005G030082P00LogP3 q11EdgeS005G030082P00LogP2_exact hBridge19
theorem q11EdgeS005G030082P00LogP4_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P00LogP4 := by
  have hBridge1 : q11EdgeS005G030082P00LogP4 = N3.frac (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601) (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521) := by simp only [q11EdgeS005G030082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP3 = N3.frac (565928204022102004778631934326708853289991205060439140442681794201) (9327910158712942191931380270776337450410718649163875146697466722541209) := by simp only [q11EdgeS005G030082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (9327910158712942191931380270776337450410718649163875146697466722541209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (565928204022102004778631934326708853289991205060439140442681794201 : Int) * (8271554065306227971401 : Int) * (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 : Int) = (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601 : Int) * 9327910158712942191931380270776337450410718649163875146697466722541209 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP3 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601) (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601 : Int) * 1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 = (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601 : Int) * 1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP3 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 3 q11EdgeS005G030082P00LogP3 q11EdgeS005G030082P00LogP4 q11EdgeS005G030082P00LogP3_exact hBridge19
theorem q11EdgeS005G030082P00LogP5_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P00LogP5 := by
  have hBridge1 : q11EdgeS005G030082P00LogP5 = N3.frac (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001) (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849) := by simp only [q11EdgeS005G030082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP4 = N3.frac (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601) (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521) := by simp only [q11EdgeS005G030082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4681105736650470233347641947410157318823220084947664874316560177900757560019327195645601 : Int) * (8271554065306227971401 : Int) * (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 : Int) = (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001 : Int) * 1963567368011971487121983871237612090337664281667315914707503434241777978792906372561752655521 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP4 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001) (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001 : Int) * 413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 = (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001 : Int) * 413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP4 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 4 q11EdgeS005G030082P00LogP4 q11EdgeS005G030082P00LogP5 q11EdgeS005G030082P00LogP4_exact hBridge19
theorem q11EdgeS005G030082P00LogP6_exact : (q11EdgeS005G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P00LogP6 := by
  have hBridge1 : q11EdgeS005G030082P00LogP6 = N3.frac (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401) (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681) := by simp only [q11EdgeS005G030082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P00LogP5 = N3.frac (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001) (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849) := by simp only [q11EdgeS005G030082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge10 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge9.trans hBridge8
  have hInt11 : (413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38720019186119502056456243544415786487564012711484010582558939746046078211736236002013254320393487634759457001 : Int) * (8271554065306227971401 : Int) * (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 : Int) = (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401 : Int) * 413339831014566002618053071938610649947738357808704373649111656140334291508652790846771378121287379103219151894255849 * 210504532591135396336969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P00LogP5 * (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401) (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401 : Int) * 87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 = (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401 : Int) * 87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P00LogP5 * (q11EdgeS005G030082P00LogY ^ 2)) = q11EdgeS005G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00LogY ^ 2) 5 q11EdgeS005G030082P00LogP5 q11EdgeS005G030082P00LogP6 q11EdgeS005G030082P00LogP5_exact hBridge19
def q11EdgeS005G030082P00LogPositive : QI := ⟨((-300969296137 : Rat) / 274877906944), ((-1203877181205 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P00LogPositive_exact : logPos q11EdgeS005G030082P00LogArgument q11EdgeS005G030082P00LogK = q11EdgeS005G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P00LogArgument q11EdgeS005G030082P00LogK q11EdgeS005G030082P00LogDown q11EdgeS005G030082P00LogUp q11EdgeS005G030082P00LogY q11EdgeS005G030082P00LogH0 q11EdgeS005G030082P00LogP6 q11EdgeS005G030082P00LogPositive
    q11EdgeS005G030082P00LogDown_exact q11EdgeS005G030082P00LogUp_exact q11EdgeS005G030082P00LogY_exact q11EdgeS005G030082P00LogH0_exact q11EdgeS005G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00LogDown = N3.frac (183929822493) (274877906944) := by simp only [q11EdgeS005G030082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P00LogUp = N3.frac (735719289973) (1099511627776) := by simp only [q11EdgeS005G030082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P00LogY = N3.frac (-90948084451) (458807729437) := by simp only [q11EdgeS005G030082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P00LogH0 = N3.frac (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436) (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255) := by simp only [q11EdgeS005G030082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P00LogP6 = N3.frac (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401) (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681) := by simp only [q11EdgeS005G030082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (183929822493 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458807729437 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-90948084451 : Int) * 1 < (0 : Int) * 458807729437 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P00LogY) = N3.frac (90948084451) (458807729437) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90948084451) (458807729437))
  have hInt18 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-90948084451 : Int) * (207348117039267309614721502061021179797198367646157022411164867400467496024984610629366200154851491127778436599323588436 : Int) * (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) = (-18857914059243115358003255442291324815495252193882034959857322005621934665360807173494949432288402692452470483852030970553695008636 : Int) * 458807729437 * 204603216352210171295936270609612271724130487115308664956310269789465474296783131469151832170037252656093480187656645255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0) = N3.frac (-18857914059243115358003255442291324815495252193882034959857322005621934665360807173494949432288402692452470483852030970553695008636) (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18857914059243115358003255442291324815495252193882034959857322005621934665360807173494949432288402692452470483852030970553695008636 : Int) * (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) = (-37715828118486230716006510884582649630990504387764069919714644011243869330721614346989898864576805384904940967704061941107390017272 : Int) * 1 * 93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) = N3.frac (-37715828118486230716006510884582649630990504387764069919714644011243869330721614346989898864576805384904940967704061941107390017272) (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39920818295436137974435285539764984614663919890699322599786005523196455749918089065849882471690539492188834850548458120595087417388764745106523302843597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (90948084451 : Int) * (320274732107681911738829674956355250006909429629153914643437542215442146259543874251703855258709466467270218476298025197016517228401 : Int) * (39920818295436137974435285539764984614663919890699322599786005523196455749918089065849882471690539492188834850548458120595087417388764745106523302843597 : Int) = (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 458807729437 * 87009907929020106392875301902506698363114307313725245251236980248006884342480378328992703481507235181668382653072906060835403818586703181681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) = N3.frac (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851) (39920818295436137974435285539764984614663919890699322599786005523196455749918089065849882471690539492188834850548458120595087417388764745106523302843597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (458807729437 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-90948084451 : Int) * (-90948084451 : Int) * (210504532591135396336969 : Int) = (8271554065306227971401 : Int) * 458807729437 * 458807729437 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) = N3.frac (8271554065306227971401) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P00LogY ^ 2) = (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogY) := pow_two q11EdgeS005G030082P00LogY
  have hBridge39 : (q11EdgeS005G030082P00LogY ^ 2) = N3.frac (8271554065306227971401) (210504532591135396336969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 210504532591135396336969 - (8271554065306227971401 : Int) * 1) * (210504532591135396336969 : Int) = (202232978525829168365568 : Int) * 1 * 210504532591135396336969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2)) = N3.frac (202232978525829168365568) (210504532591135396336969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39920818295436137974435285539764984614663919890699322599786005523196455749918089065849882471690539492188834850548458120595087417388764745106523302843597 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (210504532591135396336969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (38352171754682879823048655366818932251673142605406283627046087842561765450398463888119885039249451771785682136991164338460741608796678641628160284688384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (202232978525829168365568 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 210504532591135396336969 * (38352171754682879823048655366818932251673142605406283627046087842561765450398463888119885039249451771785682136991164338460741608796678641628160284688384 : Int) = (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 39920818295436137974435285539764984614663919890699322599786005523196455749918089065849882471690539492188834850548458120595087417388764745106523302843597 * (202232978525829168365568 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))) = N3.frac (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851) (38352171754682879823048655366818932251673142605406283627046087842561765450398463888119885039249451771785682136991164338460741608796678641628160284688384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (38352171754682879823048655366818932251673142605406283627046087842561765450398463888119885039249451771785682136991164338460741608796678641628160284688384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * (19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 : Int) = (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 1 * 38352171754682879823048655366818932251673142605406283627046087842561765450398463888119885039249451771785682136991164338460741608796678641628160284688384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2)))) = N3.frac (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851) (19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G030082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G030082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G030082P00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G030082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((735719289973 : Int) * 274877906944 - (183929822493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (735719289972 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (183929822493 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (735719289972 : Int) = (1 : Int) * 1099511627776 * (183929822493 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) / q11EdgeS005G030082P00LogDown) = N3.frac (1) (735719289972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-37715828118486230716006510884582649630990504387764069919714644011243869330721614346989898864576805384904940967704061941107390017272 : Int) * 19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 - (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435) * (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) = (-1271230714467796578812289351895435541985839982071951597951784477511523976697309875051711309711972798800834529004025456829642820913857780674265540197668831 : Int) * 93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 * 19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) = N3.frac (-1271230714467796578812289351895435541985839982071951597951784477511523976697309875051711309711972798800834529004025456829642820913857780674265540197668831) (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1271230714467796578812289351895435541985839982071951597951784477511523976697309875051711309711972798800834529004025456829642820913857780674265540197668831 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) * (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Int) = (-330389589440994862581604315678271106190265310205578387219315553796748564893415384582277624516071934768382573983468968241445636758685794810989998122083340003699982842799 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogK : Rat) * L2.hi)) = N3.frac (-330389589440994862581604315678271106190265310205578387219315553796748564893415384582277624516071934768382573983468968241445636758685794810989998122083340003699982842799) (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-37715828118486230716006510884582649630990504387764069919714644011243869330721614346989898864576805384904940967704061941107390017272 : Int) * 19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 + (29128373383250855734668209533835477016785617139420531840668603142353909954317690040183686658711389009538444457419573337462784122130510603692851 : Int) * 93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435) * (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) = (-1271230704855433362339506959454926395820132566532697941943008970090884939720519590126873596451356201426076155856338785881183619551139020371197040979028001 : Int) * 93873537130064818368905352103449802216679786036483552572016485687389550284011352822564214126143284394847747067318090083211129871435 * 19176085877341439911524327683409466125836571302703141813523043921280882725199231944059942519624725885892841068495582169230370804398339320814080142344192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) = N3.frac (-1271230704855433362339506959454926395820132566532697941943008970090884939720519590126873596451356201426076155856338785881183619551139020371197040979028001) (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (735719289972 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1271230704855433362339506959454926395820132566532697941943008970090884939720519590126873596451356201426076155856338785881183619551139020371197040979028001 : Int) * 735719289972 + (1 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) * (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) = (-1271230704851132735438883278460210357947026628300182656751211910665405393151984228013999182882656141793737738522089204819280567739548900675612806210070561 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 * 735719289972 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) / q11EdgeS005G030082P00LogDown)) = N3.frac (-1271230704851132735438883278460210357947026628300182656751211910665405393151984228013999182882656141793737738522089204819280567739548900675612806210070561) (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1271230704851132735438883278460210357947026628300182656751211910665405393151984228013999182882656141793737738522089204819280567739548900675612806210070561 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680) * (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Int) = (-330389588523878330887519182354126120836393500452205097814319101359246218669149623275064463764826957744507653996965907730663912596525812982626985315160046318937569510481 : Int) * 3164054169761337585401514067762561910763034264946018399231302247011345649657873270769890515738079771172318776301771057923011182725725987934323223486791680 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) / q11EdgeS005G030082P00LogDown)) + ((q11EdgeS005G030082P00LogK : Rat) * L2.lo)) = N3.frac (-330389588523878330887519182354126120836393500452205097814319101359246218669149623275064463764826957744507653996965907730663912596525812982626985315160046318937569510481) (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1203877184548 : Int) * 301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 ≤ (-330389589440994862581604315678271106190265310205578387219315553796748564893415384582277624516071934768382573983468968241445636758685794810989998122083340003699982842799 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-330389589440994862581604315678271106190265310205578387219315553796748564893415384582277624516071934768382573983468968241445636758685794810989998122083340003699982842799 : Int) * 1099511627776 < ((-1203877184548 : Int)+1) * 301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogK : Rat) * L2.hi))) = N3.frac (-1203877184548) 1099511627776 := root129_rdn_cert (-1203877184548 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1203877181205 : Int)-1) * 301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 < (-330389588523878330887519182354126120836393500452205097814319101359246218669149623275064463764826957744507653996965907730663912596525812982626985315160046318937569510481 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-330389588523878330887519182354126120836393500452205097814319101359246218669149623275064463764826957744507653996965907730663912596525812982626985315160046318937569510481 : Int) * 1099511627776 ≤ (-1203877181205 : Int) * 301747719741948851146842390800720397068313051695443954394464707089552464452540709568966914724166848294479253416230302612591856262753104012901613568000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) / q11EdgeS005G030082P00LogDown)) + ((q11EdgeS005G030082P00LogK : Rat) * L2.lo))) = N3.frac (-1203877181205) 1099511627776 := root129_rup_cert (-1203877181205 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P00LogPositive.lo = N3.frac (-300969296137) (274877906944) := by simp only [q11EdgeS005G030082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P00LogPositive.hi = N3.frac (-1203877181205) (1099511627776) := by simp only [q11EdgeS005G030082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1203877184548 : Int) * 274877906944 = (-300969296137 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogK : Rat) * L2.hi))) = q11EdgeS005G030082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1203877181205 : Int) * 1099511627776 = (-1203877181205 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P00LogY * q11EdgeS005G030082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P00LogY) * q11EdgeS005G030082P00LogP6) / ((1 : Rat) - (q11EdgeS005G030082P00LogY ^ 2))))) + ((q11EdgeS005G030082P00LogUp - q11EdgeS005G030082P00LogDown) / q11EdgeS005G030082P00LogDown)) + ((q11EdgeS005G030082P00LogK : Rat) * L2.lo))) = q11EdgeS005G030082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P00LogValue : QI := ⟨((-300969296137 : Rat) / 274877906944), ((-1203877181205 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P00LogValue_exact : logI q11EdgeS005G030082P00LogArgument = q11EdgeS005G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P00LogArgument q11EdgeS005G030082P00LogK q11EdgeS005G030082P00LogPositive q11EdgeS005G030082P00LogValue q11EdgeS005G030082P00LogK_exact q11EdgeS005G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00LogArgument = N3.frac (183407669968086246907938659481916252500619521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (183407669968086246907938659481916252500619521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P00LogPositive.lo = N3.frac (-300969296137) (274877906944) := by simp only [q11EdgeS005G030082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P00LogPositive.hi = N3.frac (-1203877181205) (1099511627776) := by simp only [q11EdgeS005G030082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P00LogValue.lo = N3.frac (-300969296137) (274877906944) := by simp only [q11EdgeS005G030082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P00LogValue.hi = N3.frac (-1203877181205) (1099511627776) := by simp only [q11EdgeS005G030082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-300969296137 : Int) * 274877906944 = (-300969296137 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P00LogPositive.lo = q11EdgeS005G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1203877181205 : Int) * 1099511627776 = (-1203877181205 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P00LogPositive.hi = q11EdgeS005G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P00AtanMagnitude : Rat := ((2058119866070551070763 : Rat) / 4017806940775000000000)
def q11EdgeS005G030082P00AtanReduced : Rat := ((2058119866070551070763 : Rat) / 4017806940775000000000)
def q11EdgeS005G030082P00AtanRatio : Rat := ((98432791366102141526 : Rat) / 10093733747620551070763)
def q11EdgeS005G030082P00AtanDown : Rat := ((10722295769 : Rat) / 1099511627776)
def q11EdgeS005G030082P00AtanUp : Rat := ((5361147885 : Rat) / 549755813888)
def q11EdgeS005G030082P00AtanIndex : Nat := 2
theorem q11EdgeS005G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P00AtanArgument = q11EdgeS005G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P00AtanArgument = N3.frac (-2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2058119866070551070763 : Int) * 1 < (0 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P00AtanArgument) = N3.frac (2058119866070551070763) (4017806940775000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2058119866070551070763) (4017806940775000000000))
  have hBridge8 : q11EdgeS005G030082P00AtanMagnitude = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2058119866070551070763 : Int) * 4017806940775000000000 = (2058119866070551070763 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P00AtanArgument) = q11EdgeS005G030082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P00AtanMagnitude = q11EdgeS005G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P00AtanMagnitude = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2058119866070551070763 : Int) * 1 ≤ (1 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082P00AtanReduced = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2058119866070551070763 : Int) * 4017806940775000000000 = (2058119866070551070763 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P00AtanMagnitude = q11EdgeS005G030082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082P00AtanIndex_exact : atIdx q11EdgeS005G030082P00AtanReduced = q11EdgeS005G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P00AtanReduced = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4017806940775000000000 ≤ (2058119866070551070763 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4017806940775000000000 ≤ (2058119866070551070763 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2058119866070551070763 : Int) * 8 < (5 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G030082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G030082P00AtanIndex]
theorem q11EdgeS005G030082P00AtanRatio_exact : (q11EdgeS005G030082P00AtanReduced - (q11EdgeS005G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P00AtanReduced * ((q11EdgeS005G030082P00AtanIndex : Rat) / 4)) = q11EdgeS005G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P00AtanReduced = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G030082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2058119866070551070763 : Int) * 2 - (1 : Int) * 4017806940775000000000) * (4017806940775000000000 : Int) = (49216395683051070763 : Int) * 4017806940775000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P00AtanReduced - ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (49216395683051070763) (4017806940775000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2058119866070551070763 : Int) * (1 : Int) * (8035613881550000000000 : Int) = (2058119866070551070763 : Int) * 4017806940775000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P00AtanReduced * ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2058119866070551070763) (8035613881550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8035613881550000000000 + (2058119866070551070763 : Int) * 1) * (8035613881550000000000 : Int) = (10093733747620551070763 : Int) * 1 * 8035613881550000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P00AtanReduced * ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10093733747620551070763) (8035613881550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4017806940775000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8035613881550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10093733747620551070763 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10093733747620551070763 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (49216395683051070763 : Int) * 8035613881550000000000 * (10093733747620551070763 : Int) = (98432791366102141526 : Int) * 4017806940775000000000 * (10093733747620551070763 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P00AtanReduced - ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P00AtanReduced * ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98432791366102141526) (10093733747620551070763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P00AtanRatio = N3.frac (98432791366102141526) (10093733747620551070763) := by simp only [q11EdgeS005G030082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10093733747620551070763 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10093733747620551070763 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (98432791366102141526 : Int) * 10093733747620551070763 = (98432791366102141526 : Int) * 10093733747620551070763 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P00AtanReduced - ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P00AtanReduced * ((q11EdgeS005G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P00AtanDown_exact : rdn q11EdgeS005G030082P00AtanRatio = q11EdgeS005G030082P00AtanDown := by
  have hBridge1 : q11EdgeS005G030082P00AtanRatio = N3.frac (98432791366102141526) (10093733747620551070763) := by simp only [q11EdgeS005G030082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10093733747620551070763 : Nat) := by decide +kernel
  have hInt3 : (10722295769 : Int) * 10093733747620551070763 ≤ (98432791366102141526 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (98432791366102141526 : Int) * 1099511627776 < ((10722295769 : Int)+1) * 10093733747620551070763 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P00AtanRatio) = N3.frac (10722295769) 1099511627776 := root129_rdn_cert (10722295769 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10722295769 : Int) * 1099511627776 = (10722295769 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P00AtanRatio) = q11EdgeS005G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P00AtanUp_exact : rup q11EdgeS005G030082P00AtanRatio = q11EdgeS005G030082P00AtanUp := by
  have hBridge1 : q11EdgeS005G030082P00AtanRatio = N3.frac (98432791366102141526) (10093733747620551070763) := by simp only [q11EdgeS005G030082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10093733747620551070763 : Nat) := by decide +kernel
  have hInt3 : ((10722295770 : Int)-1) * 10093733747620551070763 < (98432791366102141526 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (98432791366102141526 : Int) * 1099511627776 ≤ (10722295770 : Int) * 10093733747620551070763 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P00AtanRatio) = N3.frac (10722295770) 1099511627776 := root129_rup_cert (10722295770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P00AtanUp = N3.frac (5361147885) (549755813888) := by simp only [q11EdgeS005G030082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10722295770 : Int) * 549755813888 = (5361147885 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P00AtanRatio) = q11EdgeS005G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P00AtanH0 : Rat := ((8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G030082P00AtanH1 : Rat := ((2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G030082P00AtanH2 : Rat := ((1224341849482518545724047113346795560666637418054396428247041202103003271893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G030082P00AtanH3 : Rat := ((144677960903888606672829320323168146336842145524575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G030082P00AtanH4 : Rat := ((13297149307121899684055687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P00AtanP1 : Rat := ((114967626557915301361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082P00AtanP2 : Rat := ((13217555156360271724366961464735448452321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082P00AtanP3 : Rat := ((1519590945225075509181776387422157659158471257362151754908881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082P00AtanP4 : Rat := ((174703764311426007112064880403913021589113578586414422720869381141909354210287041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082P00AtanP5 : Rat := ((20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082P00AtanP6 : Rat := ((2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082P00AtanH6_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 6 0 = q11EdgeS005G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P00AtanH5_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 5 1 = q11EdgeS005G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-114967626557915301361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH6)) = q11EdgeS005G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 5 0 q11EdgeS005G030082P00AtanH6 q11EdgeS005G030082P00AtanH5 q11EdgeS005G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2a4508ba1708e6b : q11EdgeS005G030082P00AtanH4 = N3.frac (13297149307121899684055687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanH4_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 4 2 = q11EdgeS005G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH4 = N3.frac (13297149307121899684055687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2a4508ba1708e6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-114967626557915301361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-114967626557915301361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH5) = N3.frac (-114967626557915301361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-114967626557915301361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297149307121899684055687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH5)) = N3.frac (13297149307121899684055687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297149307121899684055687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297149307121899684055687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH5)) = q11EdgeS005G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 4 1 q11EdgeS005G030082P00AtanH5 q11EdgeS005G030082P00AtanH4 q11EdgeS005G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_146834ab06b59f1b : q11EdgeS005G030082P00AtanH3 = N3.frac (144677960903888606672829320323168146336842145524575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanH3_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 3 3 = q11EdgeS005G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH3 = N3.frac (144677960903888606672829320323168146336842145524575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_146834ab06b59f1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH4 = N3.frac (13297149307121899684055687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2a4508ba1708e6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-114967626557915301361 : Int) * (13297149307121899684055687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1528741695826032762211159391981801299310890007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH4) = N3.frac (-1528741695826032762211159391981801299310890007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1528741695826032762211159391981801299310890007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677960903888606672829320323168146336842145524575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH4)) = N3.frac (144677960903888606672829320323168146336842145524575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677960903888606672829320323168146336842145524575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677960903888606672829320323168146336842145524575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH4)) = q11EdgeS005G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 3 2 q11EdgeS005G030082P00AtanH4 q11EdgeS005G030082P00AtanH3 q11EdgeS005G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_319ea92e817d5ff4 : q11EdgeS005G030082P00AtanH2 = N3.frac (1224341849482518545724047113346795560666637418054396428247041202103003271893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanH2_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 2 4 = q11EdgeS005G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH2 = N3.frac (1224341849482518545724047113346795560666637418054396428247041202103003271893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319ea92e817d5ff4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH3 = N3.frac (144677960903888606672829320323168146336842145524575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_146834ab06b59f1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-114967626557915301361 : Int) * (144677960903888606672829320323168146336842145524575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-16633281780358935435610933609394160361784496081501946246379078556446575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH3) = N3.frac (-16633281780358935435610933609394160361784496081501946246379078556446575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-16633281780358935435610933609394160361784496081501946246379078556446575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224341849482518545724047113346795560666637418054396428247041202103003271893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH3)) = N3.frac (1224341849482518545724047113346795560666637418054396428247041202103003271893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224341849482518545724047113346795560666637418054396428247041202103003271893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224341849482518545724047113346795560666637418054396428247041202103003271893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH3)) = q11EdgeS005G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 2 3 q11EdgeS005G030082P00AtanH3 q11EdgeS005G030082P00AtanH2 q11EdgeS005G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c85faf2c4d40d3f : q11EdgeS005G030082P00AtanH1 = N3.frac (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanH1_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 1 5 = q11EdgeS005G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH1 = N3.frac (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c85faf2c4d40d3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH2 = N3.frac (1224341849482518545724047113346795560666637418054396428247041202103003271893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_319ea92e817d5ff4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114967626557915301361 : Int) * (1224341849482518545724047113346795560666637418054396428247041202103003271893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-140759676530533537625789584072537203504621851889467469370779194086378498867651513419352115946373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH2) = N3.frac (-140759676530533537625789584072537203504621851889467469370779194086378498867651513419352115946373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-140759676530533537625789584072537203504621851889467469370779194086378498867651513419352115946373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH2)) = N3.frac (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH2)) = q11EdgeS005G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 1 4 q11EdgeS005G030082P00AtanH2 q11EdgeS005G030082P00AtanH1 q11EdgeS005G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75145df4a5b4c26e : q11EdgeS005G030082P00AtanH0 = N3.frac (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanH0_exact : hsum (-q11EdgeS005G030082P00AtanDown ^ 2) 0 6 = q11EdgeS005G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge8 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (-114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P00AtanH0 = N3.frac (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75145df4a5b4c26e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P00AtanH1 = N3.frac (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c85faf2c4d40d3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114967626557915301361 : Int) * (2466924266812120611628624281041760155162619101470044481819462277840577404777772183763101858295798907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-283616427853514890497859169041591528671693538031698880147898643868263973032938780636917616182850450414424547079159412427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH1) = N3.frac (-283616427853514890497859169041591528671693538031698880147898643868263973032938780636917616182850450414424547079159412427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-283616427853514890497859169041591528671693538031698880147898643868263973032938780636917616182850450414424547079159412427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH1)) = N3.frac (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P00AtanDown ^ 2)) * q11EdgeS005G030082P00AtanH1)) = q11EdgeS005G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P00AtanDown ^ 2) 0 5 q11EdgeS005G030082P00AtanH1 q11EdgeS005G030082P00AtanH0 q11EdgeS005G030082P00AtanH1_exact hBridge33
theorem q11EdgeS005G030082P00AtanP0_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b0c9566efe56fc8 : q11EdgeS005G030082P00AtanP1 = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP1_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP1 = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0c9566efe56fc8
  have hBridge2 : q11EdgeS005G030082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP0 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114967626557915301361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (114967626557915301361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP0 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 0 q11EdgeS005G030082P00AtanP0 q11EdgeS005G030082P00AtanP1 q11EdgeS005G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6afdf73f0c47ff6 : q11EdgeS005G030082P00AtanP2 = N3.frac (13217555156360271724366961464735448452321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP2_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP2 = N3.frac (13217555156360271724366961464735448452321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6afdf73f0c47ff6
  have hBridge2 : q11EdgeS005G030082P00AtanP1 = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0c9566efe56fc8
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114967626557915301361 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13217555156360271724366961464735448452321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP1 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (13217555156360271724366961464735448452321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13217555156360271724366961464735448452321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13217555156360271724366961464735448452321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP1 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 1 q11EdgeS005G030082P00AtanP1 q11EdgeS005G030082P00AtanP2 q11EdgeS005G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a19277a5d8e6854 : q11EdgeS005G030082P00AtanP3 = N3.frac (1519590945225075509181776387422157659158471257362151754908881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP3_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP3 = N3.frac (1519590945225075509181776387422157659158471257362151754908881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a19277a5d8e6854
  have hBridge2 : q11EdgeS005G030082P00AtanP2 = N3.frac (13217555156360271724366961464735448452321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6afdf73f0c47ff6
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13217555156360271724366961464735448452321 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1519590945225075509181776387422157659158471257362151754908881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP2 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (1519590945225075509181776387422157659158471257362151754908881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1519590945225075509181776387422157659158471257362151754908881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1519590945225075509181776387422157659158471257362151754908881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP2 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 2 q11EdgeS005G030082P00AtanP2 q11EdgeS005G030082P00AtanP3 q11EdgeS005G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e08a2b36fe47eb3a : q11EdgeS005G030082P00AtanP4 = N3.frac (174703764311426007112064880403913021589113578586414422720869381141909354210287041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP4_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP4 = N3.frac (174703764311426007112064880403913021589113578586414422720869381141909354210287041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e08a2b36fe47eb3a
  have hBridge2 : q11EdgeS005G030082P00AtanP3 = N3.frac (1519590945225075509181776387422157659158471257362151754908881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a19277a5d8e6854
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1519590945225075509181776387422157659158471257362151754908881 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (174703764311426007112064880403913021589113578586414422720869381141909354210287041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP3 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (174703764311426007112064880403913021589113578586414422720869381141909354210287041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174703764311426007112064880403913021589113578586414422720869381141909354210287041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (174703764311426007112064880403913021589113578586414422720869381141909354210287041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP3 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 3 q11EdgeS005G030082P00AtanP3 q11EdgeS005G030082P00AtanP4 q11EdgeS005G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dab525bf83782e22 : q11EdgeS005G030082P00AtanP5 = N3.frac (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP5_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP5 = N3.frac (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dab525bf83782e22
  have hBridge2 : q11EdgeS005G030082P00AtanP4 = N3.frac (174703764311426007112064880403913021589113578586414422720869381141909354210287041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e08a2b36fe47eb3a
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174703764311426007112064880403913021589113578586414422720869381141909354210287041 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP4 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP4 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 4 q11EdgeS005G030082P00AtanP4 q11EdgeS005G030082P00AtanP5 q11EdgeS005G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a01144858994769 : q11EdgeS005G030082P00AtanP6 = N3.frac (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanP6_exact : (q11EdgeS005G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P00AtanP6 = N3.frac (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a01144858994769
  have hBridge2 : q11EdgeS005G030082P00AtanP5 = N3.frac (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dab525bf83782e22
  have hBridge3 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10722295769 : Int) * (10722295769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (114967626557915301361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P00AtanDown ^ 2) = (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanDown) := pow_two q11EdgeS005G030082P00AtanDown
  have hBridge10 : (q11EdgeS005G030082P00AtanDown ^ 2) = N3.frac (114967626557915301361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20085277133618076027043572671592408252120692417966903346275372438725173924455733543511854645827962801 : Int) * (114967626557915301361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P00AtanP5 * (q11EdgeS005G030082P00AtanDown ^ 2)) = N3.frac (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P00AtanP5 * (q11EdgeS005G030082P00AtanDown ^ 2)) = q11EdgeS005G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P00AtanDown ^ 2) 5 q11EdgeS005G030082P00AtanP5 q11EdgeS005G030082P00AtanP6 q11EdgeS005G030082P00AtanP5_exact hBridge19
def q11EdgeS005G030082P00AtanSeries : QI := ⟨((1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751 : Rat) / (45045 * 2 ^ 520)), ((1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G030082P00AtanShifted : QI := ⟨((6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G030082P00AtanPositive : QI := ⟨((6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G030082P00AtanValue : QI := ⟨((-8132935831 : Rat) / 17179869184), ((-260253946591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_22ac33f53cfee98f : q11EdgeS005G030082P00AtanSeries.lo = N3.frac (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d83d561ddcdeb7c0 : q11EdgeS005G030082P00AtanSeries.hi = N3.frac (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanSeries_exact : atser q11EdgeS005G030082P00AtanRatio = q11EdgeS005G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P00AtanRatio q11EdgeS005G030082P00AtanDown q11EdgeS005G030082P00AtanUp q11EdgeS005G030082P00AtanH0 q11EdgeS005G030082P00AtanP6 q11EdgeS005G030082P00AtanSeries
    q11EdgeS005G030082P00AtanDown_exact q11EdgeS005G030082P00AtanUp_exact q11EdgeS005G030082P00AtanH0_exact q11EdgeS005G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00AtanDown = N3.frac (10722295769) (1099511627776) := by simp only [q11EdgeS005G030082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P00AtanUp = N3.frac (5361147885) (549755813888) := by simp only [q11EdgeS005G030082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P00AtanH0 = N3.frac (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75145df4a5b4c26e
  have hBridge7 : q11EdgeS005G030082P00AtanP6 = N3.frac (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a01144858994769
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10722295769 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10722295769 : Int) * (8947212211143284748267262071821394553023758878615227773078086771769475746315321800611084231499494735474990066338490905135413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (95934655635886776709108294193904712939566295980652241330246461899558718438064892282565690069909648927821260193618230353978419181967597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) = N3.frac (95934655635886776709108294193904712939566295980652241330246461899558718438064892282565690069909648927821260193618230353978419181967597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10722295769 : Int) * (2309156640810038436438442499516481249318707806511514002006728162907247463575647944305985259320644478650416213480612672161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) = N3.frac (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat)) = N3.frac (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((95934655635886776709108294193904712939566295980652241330246461899558718438064892282565690069909648927821260193618230353978419181967597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) - ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat))) = N3.frac (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((95934655635886776709108294193904712939566295980652241330246461899558718438064892282565690069909648927821260193618230353978419181967597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24759460479715727859751287441515351445337814846305677233500998890673522218133151564665613387390114107786568595892174018239674386809 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1507712468522801132065957101085705605256161906412453218668599536711005171467328453127077979840374545242506247651005296636972517632819919660477563981032111421121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) + ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat))) = N3.frac (1507712468522801132065957101085705605256161906412453218668599536711005171467328453127077979840374545242506247651005296636972517632819919660477563981032111421121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5361147885 : Int) * 1099511627776 - (10722295769 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P00AtanUp - q11EdgeS005G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1507712468522801132065957101085705605256161906412453218668599536711005171467328453127077979840374545242506247651005296636972517632819919660477563981032111421121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) + ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P00AtanUp - q11EdgeS005G030082P00AtanDown)) = N3.frac (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P00AtanSeries.lo = N3.frac (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22ac33f53cfee98f
  have hBridge52 : q11EdgeS005G030082P00AtanSeries.hi = N3.frac (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83d561ddcdeb7c0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) - ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat))) = q11EdgeS005G030082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanH0) + ((q11EdgeS005G030082P00AtanDown * q11EdgeS005G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P00AtanUp - q11EdgeS005G030082P00AtanDown)) = q11EdgeS005G030082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e29bb9f7288ecdd3 : q11EdgeS005G030082P00AtanShifted.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ceecaff77bdb64c : q11EdgeS005G030082P00AtanShifted.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanShifted_exact : atanS q11EdgeS005G030082P00AtanReduced = q11EdgeS005G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P00AtanReduced q11EdgeS005G030082P00AtanRatio q11EdgeS005G030082P00AtanIndex q11EdgeS005G030082P00AtanSeries q11EdgeS005G030082P00AtanShifted
    q11EdgeS005G030082P00AtanIndex_exact q11EdgeS005G030082P00AtanRatio_exact q11EdgeS005G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P00AtanSeries.lo = N3.frac (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22ac33f53cfee98f
  have hBridge9 : q11EdgeS005G030082P00AtanSeries.hi = N3.frac (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83d561ddcdeb7c0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1507712468522801132065956929502644480826167838336031248967214020519948286568985224965155667472865573579765904518304522023481750671899550127711617580088610834751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G030082P00AtanSeries.lo) = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1507712468663420295514940971148289652472195082654898822004943162201455896713653323102214322198693733655001243491899700749336278961145373724951104792653952399041 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G030082P00AtanSeries.hi) = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P00AtanShifted.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29bb9f7288ecdd3
  have hBridge21 : q11EdgeS005G030082P00AtanShifted.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ceecaff77bdb64c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G030082P00AtanSeries.lo) = q11EdgeS005G030082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G030082P00AtanSeries.hi) = q11EdgeS005G030082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b6389bd9d5e031a : q11EdgeS005G030082P00AtanPositive.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85a57b1c6e480a4c : q11EdgeS005G030082P00AtanPositive.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P00AtanPositive_exact : atanP q11EdgeS005G030082P00AtanMagnitude = q11EdgeS005G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P00AtanMagnitude q11EdgeS005G030082P00AtanReduced q11EdgeS005G030082P00AtanShifted q11EdgeS005G030082P00AtanPositive
    q11EdgeS005G030082P00AtanReduced_exact q11EdgeS005G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00AtanMagnitude = N3.frac (2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2058119866070551070763 : Int) * 1 ≤ (1 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P00AtanShifted.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e29bb9f7288ecdd3
  have hBridge10 : q11EdgeS005G030082P00AtanShifted.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ceecaff77bdb64c
  have hBridge11 : q11EdgeS005G030082P00AtanPositive.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6389bd9d5e031a
  have hBridge12 : q11EdgeS005G030082P00AtanPositive.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85a57b1c6e480a4c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G030082P00AtanShifted.lo = q11EdgeS005G030082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G030082P00AtanShifted.hi = q11EdgeS005G030082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G030082P00AtanValue_exact : atanI q11EdgeS005G030082P00AtanArgument = q11EdgeS005G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P00AtanArgument q11EdgeS005G030082P00AtanMagnitude q11EdgeS005G030082P00AtanPositive q11EdgeS005G030082P00AtanValue
    q11EdgeS005G030082P00AtanMagnitude_exact q11EdgeS005G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00AtanArgument = N3.frac (-2058119866070551070763) (4017806940775000000000) := by simp only [q11EdgeS005G030082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4017806940775000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2058119866070551070763 : Int) * 1 < (0 : Int) * 4017806940775000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P00AtanPositive.lo = N3.frac (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6389bd9d5e031a
  have hBridge10 : q11EdgeS005G030082P00AtanPositive.hi = N3.frac (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85a57b1c6e480a4c
  have hBridge11 : (-q11EdgeS005G030082P00AtanPositive.hi) = N3.frac (-1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-520507893184 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2514978015405409683536363827082221220683210838525561128670413015306061916791728914720512722241191048162558694244332690146809187864314323218442080685107509753968423736593874944 rfl
  have hInt14 : (-1396053018722671695230360175614837089079099678386050928419150646981750485287940272393218123320455712650850201550997834417219687815567865612227783866079445730452653111429782781 : Int) * 1099511627776 < ((-520507893184 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434019583248224527158518770789762855548761980754635940175084178211745020389242391773825303935216007014675119486186177825394638557873827383301589820161328646031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P00AtanPositive.hi)) = N3.frac (-520507893184) 1099511627776 := root129_rdn_cert (-520507893184 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P00AtanPositive.lo) = N3.frac (-6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-520507893182 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12574890093239352159485671781537708662443482749410648081420218269488707246734247540617646047710612061328259308158687889974405577306523424981362868870199546075607823151332851711 rfl
  have hInt19 : (-6980265093599947987679473030884669680305346881208458773053005737519055808719311528382586411749802265064213691577583548751182258995273977412031885869085033859081016626009288463 : Int) * 1099511627776 ≤ (-520507893182 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2170097900028818893988741207822211718716381346990337262807267698100327439170608991854044083171423214557909760493906449886613554804417328027355483656144645924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P00AtanPositive.lo)) = N3.frac (-520507893182) 1099511627776 := root129_rup_cert (-520507893182 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P00AtanValue.lo = N3.frac (-8132935831) (17179869184) := by simp only [q11EdgeS005G030082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P00AtanValue.hi = N3.frac (-260253946591) (549755813888) := by simp only [q11EdgeS005G030082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-520507893184 : Int) * 17179869184 = (-8132935831 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P00AtanPositive.hi)) = q11EdgeS005G030082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-520507893182 : Int) * 549755813888 = (-260253946591 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P00AtanPositive.lo)) = q11EdgeS005G030082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P00 : EV := ⟨⟨((180727044731 : Rat) / 1099511627776), ((90363522587 : Rat) / 549755813888)⟩, ⟨((-300969296137 : Rat) / 549755813888), ((-1203877181205 : Rat) / 2199023255552)⟩, ⟨((-8132935831 : Rat) / 17179869184), ((-260253946591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G030082P00AtU_exact : edge q11EdgeS005G030082P00U q11EdgeS005G030082Y = q11EdgeS005G030082P00 := by
  refine q11Edge082_exact q11EdgeS005G030082P00U q11EdgeS005G030082Y q11EdgeS005G030082P00LogArgument q11EdgeS005G030082P00AtanArgument q11EdgeS005G030082P00LogValue q11EdgeS005G030082P00AtanValue q11EdgeS005G030082P00
    q11EdgeS005G030082P00LogArgument_exact q11EdgeS005G030082P00AtanArgument_exact q11EdgeS005G030082P00LogValue_exact q11EdgeS005G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P00U = N3.frac (-6174359598211653212289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (23413567211923171445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-6174359598211653212289 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P00LogValue.lo = N3.frac (-300969296137) (274877906944) := by simp only [q11EdgeS005G030082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P00LogValue.hi = N3.frac (-1203877181205) (1099511627776) := by simp only [q11EdgeS005G030082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-300969296137 : Int) * (549755813888 : Int) = (-300969296137 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) = N3.frac (-300969296137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1203877181205 : Int) * (2199023255552 : Int) = (-1203877181205 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) = N3.frac (-1203877181205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P00AtanValue.lo = N3.frac (-8132935831) (17179869184) := by simp only [q11EdgeS005G030082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P00AtanValue.hi = N3.frac (-260253946591) (549755813888) := by simp only [q11EdgeS005G030082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1203877181205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3402900436757 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3402900436757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6174359598211653212289 : Int) * (-3402900436757 : Int) * (51486978794448856381888544112640000 : Int) = (21010730973449209752225260139706773 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (21010730973449209752225260139706773) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1257006318223849032760950784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-8132935831 : Int) * (1257006318223849032760950784 : Int) = (-306342806537526491334609375 : Int) * 4682713442384634289 * 17179869184 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.lo) = N3.frac (-306342806537526491334609375) (1257006318223849032760950784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1257006318223849032760950784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21010730973449209752225260139706773 : Int) * 1257006318223849032760950784 + (-306342806537526491334609375 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (8462929617672124667159660139706773 : Int) * 51486978794448856381888544112640000 * 1257006318223849032760950784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.lo)) = N3.frac (8462929617672124667159660139706773) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-300969296137 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-850725110025 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-850725110025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6174359598211653212289 : Int) * (-850725110025 : Int) * (514869787944488563818885441126400 : Int) = (210107309940900938890468168283889 : Int) * 23413567211923171445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (210107309940900938890468168283889) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-260253946591 : Int) * (40224202183163169048350425088 : Int) = (-9802969809163180782637734375 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.hi) = N3.frac (-9802969809163180782637734375) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((210107309940900938890468168283889 : Int) * 40224202183163169048350425088 + (-9802969809163180782637734375 : Int) * 514869787944488563818885441126400) * (514869787944488563818885441126400 : Int) = (84629296383612224872705168283889 : Int) * 514869787944488563818885441126400 * 40224202183163169048350425088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.hi)) = N3.frac (84629296383612224872705168283889) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt79 : (180727044731 : Int) * 51486978794448856381888544112640000 ≤ (8462929617672124667159660139706773 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8462929617672124667159660139706773 : Int) * 1099511627776 < ((180727044731 : Int)+1) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.lo))) = N3.frac (180727044731) 1099511627776 := root129_rdn_cert (180727044731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (514869787944488563818885441126400 : Nat) := by decide +kernel
  have hInt83 : ((180727045174 : Int)-1) * 514869787944488563818885441126400 < (84629296383612224872705168283889 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (84629296383612224872705168283889 : Int) * 1099511627776 ≤ (180727045174 : Int) * 514869787944488563818885441126400 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.hi))) = N3.frac (180727045174) 1099511627776 := root129_rup_cert (180727045174 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P00.g.lo = N3.frac (180727044731) (1099511627776) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (180727044731 : Int) * 1099511627776 = (180727044731 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.lo))) = q11EdgeS005G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P00.g.hi = N3.frac (90363522587) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (180727045174 : Int) * 549755813888 = (90363522587 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P00AtanValue.hi))) = q11EdgeS005G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P00.l.lo = N3.frac (-300969296137) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-300969296137 : Int) * 549755813888 = (-300969296137 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.lo) = q11EdgeS005G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P00.l.hi = N3.frac (-1203877181205) (2199023255552) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1203877181205 : Int) * 2199023255552 = (-1203877181205 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P00LogValue.hi) = q11EdgeS005G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P00.a.lo = N3.frac (-8132935831) (17179869184) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-8132935831 : Int) * 17179869184 = (-8132935831 : Int) * 17179869184 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P00AtanValue.lo = q11EdgeS005G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P00.a.hi = N3.frac (-260253946591) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-260253946591 : Int) * 549755813888 = (-260253946591 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P00AtanValue.hi = q11EdgeS005G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P00_exact : edge (q11EdgeS005G030082X - pinnedEdge 0) q11EdgeS005G030082Y = q11EdgeS005G030082P00 := by
  rw [q11EdgeS005G030082P00U_exact]
  exact q11EdgeS005G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
