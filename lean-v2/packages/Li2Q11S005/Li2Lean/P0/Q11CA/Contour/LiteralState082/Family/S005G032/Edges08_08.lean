/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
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

def q11EdgeS005G032082P08U : Rat := ((-7847184612331331442569 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082P08LogArgument : Rat := ((67629481354082865965101117621290854545319761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082P08AtanArgument : Rat := ((-7847184612331331442569 : Rat) / 2459913619230000000000)
theorem q11EdgeS005G032082P08U_exact : q11EdgeS005G032082X - pinnedEdge 8 = q11EdgeS005G032082P08U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (40 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (-7847184612331331442569 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 8) = N3.frac (-7847184612331331442569) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P08U = N3.frac (-7847184612331331442569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-7847184612331331442569 : Int) * 5969507650572297845000 = (-7847184612331331442569 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 8) = q11EdgeS005G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P08LogArgument_exact : q11EdgeS005G032082P08U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P08LogArgument := by
  have hBridge1 : q11EdgeS005G032082P08U = N3.frac (-7847184612331331442569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-7847184612331331442569 : Int) * (-7847184612331331442569 : Int) * (35635021590241195227939553323391644025000000 : Int) = (61578306340009628539308217621290854545319761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08U * q11EdgeS005G032082P08U) = N3.frac (61578306340009628539308217621290854545319761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08U ^ 2) = (q11EdgeS005G032082P08U * q11EdgeS005G032082P08U) := pow_two q11EdgeS005G032082P08U
  have hBridge8 : (q11EdgeS005G032082P08U ^ 2) = N3.frac (61578306340009628539308217621290854545319761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((61578306340009628539308217621290854545319761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P08U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P08LogArgument = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 = (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P08U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P08AtanArgument_exact : q11EdgeS005G032082P08U / q11EdgeS005G032082Y = q11EdgeS005G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P08U = N3.frac (-7847184612331331442569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-7847184612331331442569 : Int) * 5213543799626461 * (2459913619230000000000 : Int) = (-7847184612331331442569 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08U / q11EdgeS005G032082Y) = N3.frac (-7847184612331331442569) (2459913619230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P08AtanArgument = N3.frac (-7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7847184612331331442569 : Int) * 2459913619230000000000 = (-7847184612331331442569 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P08U / q11EdgeS005G032082Y) = q11EdgeS005G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P08LogK : Int := 1
def q11EdgeS005G032082P08LogDown : Rat := ((1043347215897 : Rat) / 1099511627776)
def q11EdgeS005G032082P08LogUp : Rat := ((521673607949 : Rat) / 549755813888)
def q11EdgeS005G032082P08LogY : Rat := ((-56164411879 : Rat) / 2142858843673)
theorem q11EdgeS005G032082P08LogK_exact : logRed q11EdgeS005G032082P08LogArgument = q11EdgeS005G032082P08LogK := by
  have hBridge1 : q11EdgeS005G032082P08LogArgument = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9440423921219523767370012875074759145121841 : Int) * 67629481354082865965101117621290854545319761 + (-17916390816207508559518073875191223289028666 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P08LogArgument.num = (67629481354082865965101117621290854545319761 : Int) ∧ q11EdgeS005G032082P08LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (9440423921219523767370012875074759145121841) (-17916390816207508559518073875191223289028666) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 67629481354082865965101117621290854545319761 := by decide +kernel
  have hInt6 : (67629481354082865965101117621290854545319761 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 67629481354082865965101117621290854545319761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67629481354082865965101117621290854545319761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P08LogArgument / pow2z (1 : Int)) = N3.frac (67629481354082865965101117621290854545319761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (71270043180482390455879106646783288050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (67629481354082865965101117621290854545319761 : Int) * 3 ≤ (4 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (71270043180482390455879106646783288050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 71270043180482390455879106646783288050000000 ≤ (67629481354082865965101117621290854545319761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 67629481354082865965101117621290854545319761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G032082P08LogDown_exact : rdn (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK) = q11EdgeS005G032082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogArgument = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67629481354082865965101117621290854545319761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK) = N3.frac (67629481354082865965101117621290854545319761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71270043180482390455879106646783288050000000 : Nat) := by decide +kernel
  have hInt17 : (1043347215897 : Int) * 71270043180482390455879106646783288050000000 ≤ (67629481354082865965101117621290854545319761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67629481354082865965101117621290854545319761 : Int) * 1099511627776 < ((1043347215897 : Int)+1) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK)) = N3.frac (1043347215897) 1099511627776 := root129_rdn_cert (1043347215897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P08LogDown = N3.frac (1043347215897) (1099511627776) := by simp only [q11EdgeS005G032082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1043347215897 : Int) * 1099511627776 = (1043347215897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK)) = q11EdgeS005G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P08LogUp_exact : rup (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK) = q11EdgeS005G032082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G032082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogArgument = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71270043180482390455879106646783288050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67629481354082865965101117621290854545319761 : Int) * 1 * (71270043180482390455879106646783288050000000 : Int) = (67629481354082865965101117621290854545319761 : Int) * 35635021590241195227939553323391644025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK) = N3.frac (67629481354082865965101117621290854545319761) (71270043180482390455879106646783288050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71270043180482390455879106646783288050000000 : Nat) := by decide +kernel
  have hInt17 : ((1043347215898 : Int)-1) * 71270043180482390455879106646783288050000000 < (67629481354082865965101117621290854545319761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67629481354082865965101117621290854545319761 : Int) * 1099511627776 ≤ (1043347215898 : Int) * 71270043180482390455879106646783288050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK)) = N3.frac (1043347215898) 1099511627776 := root129_rup_cert (1043347215898 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082P08LogUp = N3.frac (521673607949) (549755813888) := by simp only [q11EdgeS005G032082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1043347215898 : Int) * 549755813888 = (521673607949 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082P08LogArgument / pow2z q11EdgeS005G032082P08LogK)) = q11EdgeS005G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082P08LogY_exact : logCoordinate q11EdgeS005G032082P08LogDown = q11EdgeS005G032082P08LogY := by
  have hBridge1 : q11EdgeS005G032082P08LogDown = N3.frac (1043347215897) (1099511627776) := by simp only [q11EdgeS005G032082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1043347215897 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-56164411879 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P08LogDown - (1 : Rat)) = N3.frac (-56164411879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1043347215897 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2142858843673 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P08LogDown + (1 : Rat)) = N3.frac (2142858843673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-56164411879 : Int) * 1099511627776 * (2142858843673 : Int) = (-56164411879 : Int) * 1099511627776 * (2142858843673 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P08LogDown - (1 : Rat)) / (q11EdgeS005G032082P08LogDown + (1 : Rat))) = N3.frac (-56164411879) (2142858843673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P08LogDown = ((q11EdgeS005G032082P08LogDown - (1 : Rat)) / (q11EdgeS005G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P08LogDown = N3.frac (-56164411879) (2142858843673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-56164411879 : Int) * 2142858843673 = (-56164411879 : Int) * 2142858843673 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P08LogDown = q11EdgeS005G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P08LogH0 : Rat := ((7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052 : Rat) / 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785)
def q11EdgeS005G032082P08LogH1 : Rat := ((513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587 : Rat) / 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665)
def q11EdgeS005G032082P08LogH2 : Rat := ((67128629805980746212036104876385105030537512310225817774601759515100244710752 : Rat) / 335478445083844480754030154597766107787665315098412860757131908628357211383385)
def q11EdgeS005G032082P08LogH3 : Rat := ((2088534071369508789443478189766496907857657990739215 : Rat) / 14611926857147801331871426824403566617168834973307413)
def q11EdgeS005G032082P08LogH4 : Rat := ((50538674233438878780235988 : Rat) / 454592558366851078560961971)
def q11EdgeS005G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P08LogP1 : Rat := ((3154441161713956310641 : Rat) / 4591844023907586652130929)
def q11EdgeS005G032082P08LogP2 : Rat := ((9950499042715294268393079001906108089830881 : Rat) / 21085031539895817217707686615300961929536558403041)
def q11EdgeS005G032082P08LogP3 : Rat := ((31388263759936443030020323493944000755656948093791460608390704721 : Rat) / 96819176070373587519200621817537116244636454573856525471033739863883755089)
def q11EdgeS005G032082P08LogP4 : Rat := ((99012431199077987629298492866190079581644974148460422664698729795316729911883181236161 : Rat) / 444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681)
def q11EdgeS005G032082P08LogP5 : Rat := ((312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201 : Rat) / 2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649)
def q11EdgeS005G032082P08LogP6 : Rat := ((985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841 : Rat) / 9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921)
theorem q11EdgeS005G032082P08LogH6_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 6 0 = q11EdgeS005G032082P08LogH6 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P08LogH5_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 5 1 = q11EdgeS005G032082P08LogH5 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4591844023907586652130929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH6)) = q11EdgeS005G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 5 0 q11EdgeS005G032082P08LogH6 q11EdgeS005G032082P08LogH5 q11EdgeS005G032082P08LogH6_exact hBridge32
theorem q11EdgeS005G032082P08LogH4_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 4 2 = q11EdgeS005G032082P08LogH4 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH4 = N3.frac (50538674233438878780235988) (454592558366851078560961971) := by simp only [q11EdgeS005G032082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50510284262983453173440219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (1 : Int) * (50510284262983453173440219 : Int) = (3154441161713956310641 : Int) * 4591844023907586652130929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH5) = N3.frac (3154441161713956310641) (50510284262983453173440219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50510284262983453173440219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (454592558366851078560961971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50510284262983453173440219 + (3154441161713956310641 : Int) * 9) * (454592558366851078560961971 : Int) = (50538674233438878780235988 : Int) * 9 * 50510284262983453173440219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH5)) = N3.frac (50538674233438878780235988) (454592558366851078560961971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (454592558366851078560961971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (454592558366851078560961971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50538674233438878780235988 : Int) * 454592558366851078560961971 = (50538674233438878780235988 : Int) * 454592558366851078560961971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH5)) = q11EdgeS005G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 4 1 q11EdgeS005G032082P08LogH5 q11EdgeS005G032082P08LogH4 q11EdgeS005G032082P08LogH5_exact hBridge32
theorem q11EdgeS005G032082P08LogH3_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 3 3 = q11EdgeS005G032082P08LogH3 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH3 = N3.frac (2088534071369508789443478189766496907857657990739215) (14611926857147801331871426824403566617168834973307413) := by simp only [q11EdgeS005G032082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH4 = N3.frac (50538674233438878780235988) (454592558366851078560961971) := by simp only [q11EdgeS005G032082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (454592558366851078560961971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2087418122449685904553060974914795231024119281901059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (50538674233438878780235988 : Int) * (2087418122449685904553060974914795231024119281901059 : Int) = (159421274260412127202459264528810976219815548308 : Int) * 4591844023907586652130929 * 454592558366851078560961971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH4) = N3.frac (159421274260412127202459264528810976219815548308) (2087418122449685904553060974914795231024119281901059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2087418122449685904553060974914795231024119281901059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14611926857147801331871426824403566617168834973307413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2087418122449685904553060974914795231024119281901059 + (159421274260412127202459264528810976219815548308 : Int) * 7) * (14611926857147801331871426824403566617168834973307413 : Int) = (2088534071369508789443478189766496907857657990739215 : Int) * 7 * 2087418122449685904553060974914795231024119281901059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH4)) = N3.frac (2088534071369508789443478189766496907857657990739215) (14611926857147801331871426824403566617168834973307413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14611926857147801331871426824403566617168834973307413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14611926857147801331871426824403566617168834973307413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2088534071369508789443478189766496907857657990739215 : Int) * 14611926857147801331871426824403566617168834973307413 = (2088534071369508789443478189766496907857657990739215 : Int) * 14611926857147801331871426824403566617168834973307413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH4)) = q11EdgeS005G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 3 2 q11EdgeS005G032082P08LogH4 q11EdgeS005G032082P08LogH3 q11EdgeS005G032082P08LogH4_exact hBridge32
theorem q11EdgeS005G032082P08LogH2_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 2 4 = q11EdgeS005G032082P08LogH2 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH2 = N3.frac (67128629805980746212036104876385105030537512310225817774601759515100244710752) (335478445083844480754030154597766107787665315098412860757131908628357211383385) := by simp only [q11EdgeS005G032082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH3 = N3.frac (2088534071369508789443478189766496907857657990739215) (14611926857147801331871426824403566617168834973307413) := by simp only [q11EdgeS005G032082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14611926857147801331871426824403566617168834973307413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67095689016768896150806030919553221557533063019682572151426381725671442276677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (2088534071369508789443478189766496907857657990739215 : Int) * (67095689016768896150806030919553221557533063019682572151426381725671442276677 : Int) = (6588157842370012246014791366376694600889858108649124635075557885760486815 : Int) * 4591844023907586652130929 * 14611926857147801331871426824403566617168834973307413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH3) = N3.frac (6588157842370012246014791366376694600889858108649124635075557885760486815) (67095689016768896150806030919553221557533063019682572151426381725671442276677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67095689016768896150806030919553221557533063019682572151426381725671442276677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (335478445083844480754030154597766107787665315098412860757131908628357211383385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67095689016768896150806030919553221557533063019682572151426381725671442276677 + (6588157842370012246014791366376694600889858108649124635075557885760486815 : Int) * 5) * (335478445083844480754030154597766107787665315098412860757131908628357211383385 : Int) = (67128629805980746212036104876385105030537512310225817774601759515100244710752 : Int) * 5 * 67095689016768896150806030919553221557533063019682572151426381725671442276677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH3)) = N3.frac (67128629805980746212036104876385105030537512310225817774601759515100244710752) (335478445083844480754030154597766107787665315098412860757131908628357211383385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335478445083844480754030154597766107787665315098412860757131908628357211383385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (335478445083844480754030154597766107787665315098412860757131908628357211383385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67128629805980746212036104876385105030537512310225817774601759515100244710752 : Int) * 335478445083844480754030154597766107787665315098412860757131908628357211383385 = (67128629805980746212036104876385105030537512310225817774601759515100244710752 : Int) * 335478445083844480754030154597766107787665315098412860757131908628357211383385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH3)) = q11EdgeS005G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 2 3 q11EdgeS005G032082P08LogH3 q11EdgeS005G032082P08LogH2 q11EdgeS005G032082P08LogH3_exact hBridge32
theorem q11EdgeS005G032082P08LogH1_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 1 5 = q11EdgeS005G032082P08LogH1 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH1 = N3.frac (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587) (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665) := by simp only [q11EdgeS005G032082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH2 = N3.frac (67128629805980746212036104876385105030537512310225817774601759515100244710752) (335478445083844480754030154597766107787665315098412860757131908628357211383385) := by simp only [q11EdgeS005G032082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (335478445083844480754030154597766107787665315098412860757131908628357211383385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (67128629805980746212036104876385105030537512310225817774601759515100244710752 : Int) * (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) = (211753312989444018699405004042407425541867749738248372723252156113397446093196735906036772104712032 : Int) * 4591844023907586652130929 * 335478445083844480754030154597766107787665315098412860757131908628357211383385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH2) = N3.frac (211753312989444018699405004042407425541867749738248372723252156113397446093196735906036772104712032) (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 + (211753312989444018699405004042407425541867749738248372723252156113397446093196735906036772104712032 : Int) * 3) * (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) = (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587 : Int) * 3 * 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH2)) = N3.frac (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587) (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587 : Int) * 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 = (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587 : Int) * 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH2)) = q11EdgeS005G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 1 4 q11EdgeS005G032082P08LogH2 q11EdgeS005G032082P08LogH1 q11EdgeS005G032082P08LogH2_exact hBridge32
theorem q11EdgeS005G032082P08LogH0_exact : hsum (q11EdgeS005G032082P08LogY ^ 2) 0 6 = q11EdgeS005G032082P08LogH0 := by
  have hBridge1 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge8 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P08LogH0 = N3.frac (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052) (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785) := by simp only [q11EdgeS005G032082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P08LogH1 = N3.frac (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587) (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665) := by simp only [q11EdgeS005G032082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3154441161713956310641 : Int) * (513699984382343034567922080825418943670821232021894235175120658858290671086158240456625990740849783587 : Int) * (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) = (1620436375507479375488656214099868349336054845999005353002016506525966913126976493819978009974074280996903562325957795249267 : Int) * 4591844023907586652130929 * 1540464693208060771647668027464129608735838092816467960407192220106531820920195131162159861906235214665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH1) = N3.frac (1620436375507479375488656214099868349336054845999005353002016506525966913126976493819978009974074280996903562325957795249267) (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 + (1620436375507479375488656214099868349336054845999005353002016506525966913126976493819978009974074280996903562325957795249267 : Int) * 1) * (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) = (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052 : Int) * 1 * 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH1)) = N3.frac (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052) (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052 : Int) * 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 = (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052 : Int) * 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P08LogY ^ 2) * q11EdgeS005G032082P08LogH1)) = q11EdgeS005G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 0 5 q11EdgeS005G032082P08LogH1 q11EdgeS005G032082P08LogH0 q11EdgeS005G032082P08LogH1_exact hBridge32
theorem q11EdgeS005G032082P08LogP0_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P08LogP0 := by
  have hBridge1 : q11EdgeS005G032082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P08LogP1_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P08LogP1 := by
  have hBridge1 : q11EdgeS005G032082P08LogP1 = N3.frac (3154441161713956310641) (4591844023907586652130929) := by simp only [q11EdgeS005G032082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3154441161713956310641 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 1 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP0 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3154441161713956310641 : Int) * 4591844023907586652130929 = (3154441161713956310641 : Int) * 4591844023907586652130929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP0 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 0 q11EdgeS005G032082P08LogP0 q11EdgeS005G032082P08LogP1 q11EdgeS005G032082P08LogP0_exact hBridge19
theorem q11EdgeS005G032082P08LogP2_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P08LogP2 := by
  have hBridge1 : q11EdgeS005G032082P08LogP2 = N3.frac (9950499042715294268393079001906108089830881) (21085031539895817217707686615300961929536558403041) := by simp only [q11EdgeS005G032082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP1 = N3.frac (3154441161713956310641) (4591844023907586652130929) := by simp only [q11EdgeS005G032082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21085031539895817217707686615300961929536558403041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3154441161713956310641 : Int) * (3154441161713956310641 : Int) * (21085031539895817217707686615300961929536558403041 : Int) = (9950499042715294268393079001906108089830881 : Int) * 4591844023907586652130929 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP1 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (9950499042715294268393079001906108089830881) (21085031539895817217707686615300961929536558403041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21085031539895817217707686615300961929536558403041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21085031539895817217707686615300961929536558403041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9950499042715294268393079001906108089830881 : Int) * 21085031539895817217707686615300961929536558403041 = (9950499042715294268393079001906108089830881 : Int) * 21085031539895817217707686615300961929536558403041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP1 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 1 q11EdgeS005G032082P08LogP1 q11EdgeS005G032082P08LogP2 q11EdgeS005G032082P08LogP1_exact hBridge19
theorem q11EdgeS005G032082P08LogP3_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P08LogP3 := by
  have hBridge1 : q11EdgeS005G032082P08LogP3 = N3.frac (31388263759936443030020323493944000755656948093791460608390704721) (96819176070373587519200621817537116244636454573856525471033739863883755089) := by simp only [q11EdgeS005G032082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP2 = N3.frac (9950499042715294268393079001906108089830881) (21085031539895817217707686615300961929536558403041) := by simp only [q11EdgeS005G032082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (21085031539895817217707686615300961929536558403041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96819176070373587519200621817537116244636454573856525471033739863883755089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9950499042715294268393079001906108089830881 : Int) * (3154441161713956310641 : Int) * (96819176070373587519200621817537116244636454573856525471033739863883755089 : Int) = (31388263759936443030020323493944000755656948093791460608390704721 : Int) * 21085031539895817217707686615300961929536558403041 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP2 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (31388263759936443030020323493944000755656948093791460608390704721) (96819176070373587519200621817537116244636454573856525471033739863883755089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96819176070373587519200621817537116244636454573856525471033739863883755089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96819176070373587519200621817537116244636454573856525471033739863883755089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31388263759936443030020323493944000755656948093791460608390704721 : Int) * 96819176070373587519200621817537116244636454573856525471033739863883755089 = (31388263759936443030020323493944000755656948093791460608390704721 : Int) * 96819176070373587519200621817537116244636454573856525471033739863883755089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP2 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 2 q11EdgeS005G032082P08LogP2 q11EdgeS005G032082P08LogP3 q11EdgeS005G032082P08LogP2_exact hBridge19
theorem q11EdgeS005G032082P08LogP4_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P08LogP4 := by
  have hBridge1 : q11EdgeS005G032082P08LogP4 = N3.frac (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161) (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681) := by simp only [q11EdgeS005G032082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP3 = N3.frac (31388263759936443030020323493944000755656948093791460608390704721) (96819176070373587519200621817537116244636454573856525471033739863883755089) := by simp only [q11EdgeS005G032082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (96819176070373587519200621817537116244636454573856525471033739863883755089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31388263759936443030020323493944000755656948093791460608390704721 : Int) * (3154441161713956310641 : Int) * (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 : Int) = (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161 : Int) * 96819176070373587519200621817537116244636454573856525471033739863883755089 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP3 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161) (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161 : Int) * 444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 = (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161 : Int) * 444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP3 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 3 q11EdgeS005G032082P08LogP3 q11EdgeS005G032082P08LogP4 q11EdgeS005G032082P08LogP3_exact hBridge19
theorem q11EdgeS005G032082P08LogP5_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P08LogP5 := by
  have hBridge1 : q11EdgeS005G032082P08LogP5 = N3.frac (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201) (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649) := by simp only [q11EdgeS005G032082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP4 = N3.frac (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161) (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681) := by simp only [q11EdgeS005G032082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99012431199077987629298492866190079581644974148460422664698729795316729911883181236161 : Int) * (3154441161713956310641 : Int) * (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 : Int) = (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201 : Int) * 444578555038401377098894091620239425320588194175026828400344075066820150337718652572051908198047681 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP4 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201) (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201 : Int) * 2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 = (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201 : Int) * 2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP4 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 4 q11EdgeS005G032082P08LogP4 q11EdgeS005G032082P08LogP5 q11EdgeS005G032082P08LogP4_exact hBridge19
theorem q11EdgeS005G032082P08LogP6_exact : (q11EdgeS005G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P08LogP6 := by
  have hBridge1 : q11EdgeS005G032082P08LogP6 = N3.frac (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841) (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921) := by simp only [q11EdgeS005G032082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P08LogP5 = N3.frac (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201) (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649) := by simp only [q11EdgeS005G032082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge10 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge9.trans hBridge8
  have hInt11 : (2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (312328888495742739513397539301023442207893293446629912517897598906656001180387483482921885122868865298289201 : Int) * (3154441161713956310641 : Int) * (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 : Int) = (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841 : Int) * 2041435381110553461283034577422408406405673218253823351394604385112230315297775452204160568174336889863144295023616196825649 * 4591844023907586652130929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P08LogP5 * (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841) (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841 : Int) * 9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 = (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841 : Int) * 9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P08LogP5 * (q11EdgeS005G032082P08LogY ^ 2)) = q11EdgeS005G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08LogY ^ 2) 5 q11EdgeS005G032082P08LogP5 q11EdgeS005G032082P08LogP6 q11EdgeS005G032082P08LogP5_exact hBridge19
def q11EdgeS005G032082P08LogPositive : QI := ⟨((704473697987 : Rat) / 1099511627776), ((704473697989 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P08LogPositive_exact : logPos q11EdgeS005G032082P08LogArgument q11EdgeS005G032082P08LogK = q11EdgeS005G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P08LogArgument q11EdgeS005G032082P08LogK q11EdgeS005G032082P08LogDown q11EdgeS005G032082P08LogUp q11EdgeS005G032082P08LogY q11EdgeS005G032082P08LogH0 q11EdgeS005G032082P08LogP6 q11EdgeS005G032082P08LogPositive
    q11EdgeS005G032082P08LogDown_exact q11EdgeS005G032082P08LogUp_exact q11EdgeS005G032082P08LogY_exact q11EdgeS005G032082P08LogH0_exact q11EdgeS005G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08LogDown = N3.frac (1043347215897) (1099511627776) := by simp only [q11EdgeS005G032082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P08LogUp = N3.frac (521673607949) (549755813888) := by simp only [q11EdgeS005G032082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P08LogY = N3.frac (-56164411879) (2142858843673) := by simp only [q11EdgeS005G032082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P08LogH0 = N3.frac (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052) (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785) := by simp only [q11EdgeS005G032082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P08LogP6 = N3.frac (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841) (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921) := by simp only [q11EdgeS005G032082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1043347215897 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2142858843673 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-56164411879 : Int) * 1 < (0 : Int) * 2142858843673 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082P08LogY) = N3.frac (56164411879) (2142858843673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56164411879) (2142858843673))
  have hInt18 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-56164411879 : Int) * (7075194031923575222721203466982744996544993756095496917935306210920404009419918918381236346734051397656791885819156079796123052 : Int) * (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) = (-397374111732798353459152830706181667371979461272830755756093600306120418470143321998747942123216519172351674956932221373856445439894534708 : Int) * 2142858843673 * 7073573595548067743345714810768645128195657701249497912582304194413878042506791941887416368724077323375794982256830122000873785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0) = N3.frac (-397374111732798353459152830706181667371979461272830755756093600306120418470143321998747942123216519172351674956932221373856445439894534708) (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-397374111732798353459152830706181667371979461272830755756093600306120418470143321998747942123216519172351674956932221373856445439894534708 : Int) * (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) = (-794748223465596706918305661412363334743958922545661511512187200612240836940286643997495884246433038344703349913864442747712890879789069416 : Int) * 1 * 15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) = N3.frac (-794748223465596706918305661412363334743958922545661511512187200612240836940286643997495884246433038344703349913864442747712890879789069416) (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20087057775394805908498277112315475188484220424505494595060684545756236113296628660174951823202412724321460953439063951618333675022947702878095044492060042203833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56164411879 : Int) * (985223101863339451724987063465311114277009822658102727898448010550415039588307377769008023813572325135408278562214910915011687841 : Int) * (20087057775394805908498277112315475188484220424505494595060684545756236113296628660174951823202412724321460953439063951618333675022947702878095044492060042203833 : Int) = (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 2142858843673 * 9373952854946001516498218586445721417874210350063712073202484070711588319822767589052168489368995422427891128312222300806123638159037848671333397921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) = N3.frac (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239) (20087057775394805908498277112315475188484220424505494595060684545756236113296628660174951823202412724321460953439063951618333675022947702878095044492060042203833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2142858843673 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-56164411879 : Int) * (-56164411879 : Int) * (4591844023907586652130929 : Int) = (3154441161713956310641 : Int) * 2142858843673 * 2142858843673 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) = N3.frac (3154441161713956310641) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082P08LogY ^ 2) = (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogY) := pow_two q11EdgeS005G032082P08LogY
  have hBridge39 : (q11EdgeS005G032082P08LogY ^ 2) = N3.frac (3154441161713956310641) (4591844023907586652130929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4591844023907586652130929 - (3154441161713956310641 : Int) * 1) * (4591844023907586652130929 : Int) = (4588689582745872695820288 : Int) * 1 * 4591844023907586652130929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2)) = N3.frac (4588689582745872695820288) (4591844023907586652130929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20087057775394805908498277112315475188484220424505494595060684545756236113296628660174951823202412724321460953439063951618333675022947702878095044492060042203833 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4591844023907586652130929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20073258647738350700030000061989438838968552962307997838634437803596788914407425101741684182367678887197359796699014620027424227190777422394586933373140809547776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4588689582745872695820288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 4591844023907586652130929 * (20073258647738350700030000061989438838968552962307997838634437803596788914407425101741684182367678887197359796699014620027424227190777422394586933373140809547776 : Int) = (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 20087057775394805908498277112315475188484220424505494595060684545756236113296628660174951823202412724321460953439063951618333675022947702878095044492060042203833 * (4588689582745872695820288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))) = N3.frac (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239) (20073258647738350700030000061989438838968552962307997838634437803596788914407425101741684182367678887197359796699014620027424227190777422394586933373140809547776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20073258647738350700030000061989438838968552962307997838634437803596788914407425101741684182367678887197359796699014620027424227190777422394586933373140809547776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * (10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 : Int) = (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 1 * 20073258647738350700030000061989438838968552962307997838634437803596788914407425101741684182367678887197359796699014620027424227190777422394586933373140809547776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2)))) = N3.frac (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239) (10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G032082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G032082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((521673607949 : Int) * 1099511627776 - (1043347215897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1043347215897 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1043347215897 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1043347215897 : Int) = (1 : Int) * 1099511627776 * (1043347215897 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) / q11EdgeS005G032082P08LogDown) = N3.frac (1) (1043347215897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-794748223465596706918305661412363334743958922545661511512187200612240836940286643997495884246433038344703349913864442747712890879789069416 : Int) * 10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 - (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305) * (8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680 : Int) = (-459417094220505485609432315342815206056978259644823459654769671449118901515941971659620204347803605549250155874941972667979954491802390929108210372746365724031 : Int) * 15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 * 10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) = N3.frac (-459417094220505485609432315342815206056978259644823459654769671449118901515941971659620204347803605549250155874941972667979954491802390929108210372746365724031) (8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-459417094220505485609432315342815206056978259644823459654769671449118901515941971659620204347803605549250155874941972667979954491802390929108210372746365724031 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680) * (835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000 : Int) = (535395933428557796529951059194776879542737540822165782961339260694348605266442433175155700502882819433656477910835678964624925465394972042243440314891973989932386995123349681 : Int) * 8762136711314359432552777804836659810660876293070951437499159358712884049939749052347560555795415387268688800146395270646891527742006017711922867742244004167680 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogK : Rat) * L2.lo)) = N3.frac (535395933428557796529951059194776879542737540822165782961339260694348605266442433175155700502882819433656477910835678964624925465394972042243440314891973989932386995123349681) (835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-794748223465596706918305661412363334743958922545661511512187200612240836940286643997495884246433038344703349913864442747712890879789069416 : Int) * 10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 + (55334476085758569337072210468412446451130416980298428206381898149421647777833786157473014770721316379260775003994604183146009200000900263239 : Int) * 15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305) * (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) = (-28943276935891845587307443497163915354511687206098508848626143433461663692802335418119691618349910672280728195341999476364051882544144168387756241482922011657663 : Int) * 15157669735591997425195268979683328907730231910599216384227943603483660488149748922841663253033568935562896928515986547137187916020718812305 * 10036629323869175350015000030994719419484276481153998919317218901798394457203712550870842091183839443598679898349507310013712113595388711197293466686570404773888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) = N3.frac (-28943276935891845587307443497163915354511687206098508848626143433461663692802335418119691618349910672280728195341999476364051882544144168387756241482922011657663) (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1043347215897 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-28943276935891845587307443497163915354511687206098508848626143433461663692802335418119691618349910672280728195341999476364051882544144168387756241482922011657663 : Int) * 1043347215897 + (1 : Int) * 552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840) * (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) = (-28943276935362765138917863541228180402432138773071560804260780801265710825358162508673835580362630043999643028665444922183013054592356002091656631011205949162943 : Int) * 552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 * 1043347215897 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) / q11EdgeS005G032082P08LogDown)) = N3.frac (-28943276935362765138917863541228180402432138773071560804260780801265710825358162508673835580362630043999643028665444922183013054592356002091656631011205949162943) (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-28943276935362765138917863541228180402432138773071560804260780801265710825358162508673835580362630043999643028665444922183013054592356002091656631011205949162943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840) * (52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000 : Int) = (33729943806049598225514227190141875248599416650533419683816622541260694339151732202071814459735588084821171888830704045875958953383033408843842804131060254783753108493880474737 : Int) * 552014612812804644250825001704709568071635206463469940562447039598911695146204190297896315015111169397927394409222902050754166247746379115851140667761372262563840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) / q11EdgeS005G032082P08LogDown)) + ((q11EdgeS005G032082P08LogK : Rat) * L2.hi)) = N3.frac (33729943806049598225514227190141875248599416650533419683816622541260694339151732202071814459735588084821171888830704045875958953383033408843842804131060254783753108493880474737) (52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (704473697987 : Int) * 835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000 ≤ (535395933428557796529951059194776879542737540822165782961339260694348605266442433175155700502882819433656477910835678964624925465394972042243440314891973989932386995123349681 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (535395933428557796529951059194776879542737540822165782961339260694348605266442433175155700502882819433656477910835678964624925465394972042243440314891973989932386995123349681 : Int) * 1099511627776 < ((704473697987 : Int)+1) * 835622473842082923178937702640214901987159375483603614568630157347954182619070916399723105983296908118122940077437903465928223394585229655449187063431168000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogK : Rat) * L2.lo))) = N3.frac (704473697987) 1099511627776 := root129_rdn_cert (704473697987 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((704473697989 : Int)-1) * 52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000 < (33729943806049598225514227190141875248599416650533419683816622541260694339151732202071814459735588084821171888830704045875958953383033408843842804131060254783753108493880474737 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (33729943806049598225514227190141875248599416650533419683816622541260694339151732202071814459735588084821171888830704045875958953383033408843842804131060254783753108493880474737 : Int) * 1099511627776 ≤ (704473697989 : Int) * 52644215852051224160273075266333538825191040655467027717823699912921113505001467733182555676947705211441745224878587918353478073858869468293298784996163584000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) / q11EdgeS005G032082P08LogDown)) + ((q11EdgeS005G032082P08LogK : Rat) * L2.hi))) = N3.frac (704473697989) 1099511627776 := root129_rup_cert (704473697989 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082P08LogPositive.lo = N3.frac (704473697987) (1099511627776) := by simp only [q11EdgeS005G032082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082P08LogPositive.hi = N3.frac (704473697989) (1099511627776) := by simp only [q11EdgeS005G032082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (704473697987 : Int) * 1099511627776 = (704473697987 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogK : Rat) * L2.lo))) = q11EdgeS005G032082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (704473697989 : Int) * 1099511627776 = (704473697989 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082P08LogY * q11EdgeS005G032082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082P08LogY) * q11EdgeS005G032082P08LogP6) / ((1 : Rat) - (q11EdgeS005G032082P08LogY ^ 2))))) + ((q11EdgeS005G032082P08LogUp - q11EdgeS005G032082P08LogDown) / q11EdgeS005G032082P08LogDown)) + ((q11EdgeS005G032082P08LogK : Rat) * L2.hi))) = q11EdgeS005G032082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082P08LogValue : QI := ⟨((704473697987 : Rat) / 1099511627776), ((704473697989 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082P08LogValue_exact : logI q11EdgeS005G032082P08LogArgument = q11EdgeS005G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P08LogArgument q11EdgeS005G032082P08LogK q11EdgeS005G032082P08LogPositive q11EdgeS005G032082P08LogValue q11EdgeS005G032082P08LogK_exact q11EdgeS005G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08LogArgument = N3.frac (67629481354082865965101117621290854545319761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (67629481354082865965101117621290854545319761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P08LogPositive.lo = N3.frac (704473697987) (1099511627776) := by simp only [q11EdgeS005G032082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P08LogPositive.hi = N3.frac (704473697989) (1099511627776) := by simp only [q11EdgeS005G032082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P08LogValue.lo = N3.frac (704473697987) (1099511627776) := by simp only [q11EdgeS005G032082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P08LogValue.hi = N3.frac (704473697989) (1099511627776) := by simp only [q11EdgeS005G032082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (704473697987 : Int) * 1099511627776 = (704473697987 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P08LogPositive.lo = q11EdgeS005G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (704473697989 : Int) * 1099511627776 = (704473697989 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P08LogPositive.hi = q11EdgeS005G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P08AtanMagnitude : Rat := ((7847184612331331442569 : Rat) / 2459913619230000000000)
def q11EdgeS005G032082P08AtanReduced : Rat := ((2459913619230000000000 : Rat) / 7847184612331331442569)
def q11EdgeS005G032082P08AtanRatio : Rat := ((1992469864588668557431 : Rat) / 33848652068555325770276)
def q11EdgeS005G032082P08AtanDown : Rat := ((64721743709 : Rat) / 1099511627776)
def q11EdgeS005G032082P08AtanUp : Rat := ((32360871855 : Rat) / 549755813888)
def q11EdgeS005G032082P08AtanIndex : Nat := 1
theorem q11EdgeS005G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P08AtanArgument = q11EdgeS005G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P08AtanArgument = N3.frac (-7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-7847184612331331442569 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P08AtanArgument) = N3.frac (7847184612331331442569) (2459913619230000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-7847184612331331442569) (2459913619230000000000))
  have hBridge8 : q11EdgeS005G032082P08AtanMagnitude = N3.frac (7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7847184612331331442569 : Int) * 2459913619230000000000 = (7847184612331331442569 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P08AtanArgument) = q11EdgeS005G032082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P08AtanMagnitude = q11EdgeS005G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P08AtanMagnitude = N3.frac (7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2459913619230000000000 < (7847184612331331442569 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2459913619230000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2459913619230000000000 * (7847184612331331442569 : Int) = (2459913619230000000000 : Int) * 1 * (7847184612331331442569 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P08AtanMagnitude) = N3.frac (2459913619230000000000) (7847184612331331442569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P08AtanReduced = N3.frac (2459913619230000000000) (7847184612331331442569) := by simp only [q11EdgeS005G032082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459913619230000000000 : Int) * 7847184612331331442569 = (2459913619230000000000 : Int) * 7847184612331331442569 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P08AtanMagnitude) = q11EdgeS005G032082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P08AtanIndex_exact : atIdx q11EdgeS005G032082P08AtanReduced = q11EdgeS005G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P08AtanReduced = N3.frac (2459913619230000000000) (7847184612331331442569) := by simp only [q11EdgeS005G032082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (7847184612331331442569 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 7847184612331331442569 ≤ (2459913619230000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7847184612331331442569 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2459913619230000000000 : Int) * 8 < (3 : Int) * 7847184612331331442569 := by decide +kernel
  have hBridge25 : q11EdgeS005G032082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G032082P08AtanIndex]
theorem q11EdgeS005G032082P08AtanRatio_exact : (q11EdgeS005G032082P08AtanReduced - (q11EdgeS005G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P08AtanReduced * ((q11EdgeS005G032082P08AtanIndex : Rat) / 4)) = q11EdgeS005G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P08AtanReduced = N3.frac (2459913619230000000000) (7847184612331331442569) := by simp only [q11EdgeS005G032082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G032082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G032082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G032082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31388738449325325770276 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2459913619230000000000 : Int) * 4 - (1 : Int) * 7847184612331331442569) * (31388738449325325770276 : Int) = (1992469864588668557431 : Int) * 7847184612331331442569 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P08AtanReduced - ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1992469864588668557431) (31388738449325325770276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2459913619230000000000 : Int) * (1 : Int) * (7847184612331331442569 : Int) = (614978404807500000000 : Int) * 7847184612331331442569 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P08AtanReduced * ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (614978404807500000000) (7847184612331331442569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 7847184612331331442569 + (614978404807500000000 : Int) * 1) * (7847184612331331442569 : Int) = (8462163017138831442569 : Int) * 1 * 7847184612331331442569 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P08AtanReduced * ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8462163017138831442569) (7847184612331331442569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31388738449325325770276 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7847184612331331442569 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33848652068555325770276 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8462163017138831442569 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1992469864588668557431 : Int) * 7847184612331331442569 * (33848652068555325770276 : Int) = (1992469864588668557431 : Int) * 31388738449325325770276 * (8462163017138831442569 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P08AtanReduced - ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P08AtanReduced * ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1992469864588668557431) (33848652068555325770276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P08AtanRatio = N3.frac (1992469864588668557431) (33848652068555325770276) := by simp only [q11EdgeS005G032082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (33848652068555325770276 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (33848652068555325770276 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1992469864588668557431 : Int) * 33848652068555325770276 = (1992469864588668557431 : Int) * 33848652068555325770276 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P08AtanReduced - ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P08AtanReduced * ((q11EdgeS005G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P08AtanDown_exact : rdn q11EdgeS005G032082P08AtanRatio = q11EdgeS005G032082P08AtanDown := by
  have hBridge1 : q11EdgeS005G032082P08AtanRatio = N3.frac (1992469864588668557431) (33848652068555325770276) := by simp only [q11EdgeS005G032082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33848652068555325770276 : Nat) := by decide +kernel
  have hInt3 : (64721743709 : Int) * 33848652068555325770276 ≤ (1992469864588668557431 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1992469864588668557431 : Int) * 1099511627776 < ((64721743709 : Int)+1) * 33848652068555325770276 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P08AtanRatio) = N3.frac (64721743709) 1099511627776 := root129_rdn_cert (64721743709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64721743709 : Int) * 1099511627776 = (64721743709 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P08AtanRatio) = q11EdgeS005G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P08AtanUp_exact : rup q11EdgeS005G032082P08AtanRatio = q11EdgeS005G032082P08AtanUp := by
  have hBridge1 : q11EdgeS005G032082P08AtanRatio = N3.frac (1992469864588668557431) (33848652068555325770276) := by simp only [q11EdgeS005G032082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33848652068555325770276 : Nat) := by decide +kernel
  have hInt3 : ((64721743710 : Int)-1) * 33848652068555325770276 < (1992469864588668557431 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1992469864588668557431 : Int) * 1099511627776 ≤ (64721743710 : Int) * 33848652068555325770276 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P08AtanRatio) = N3.frac (64721743710) 1099511627776 := root129_rup_cert (64721743710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P08AtanUp = N3.frac (32360871855) (549755813888) := by simp only [q11EdgeS005G032082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64721743710 : Int) * 549755813888 = (32360871855 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P08AtanRatio) = q11EdgeS005G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P08AtanH0 : Rat := ((1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G032082P08AtanH1 : Rat := ((351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G032082P08AtanH2 : Rat := ((174486103579623340526384682794315582855077472335178021051431285383733593499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G032082P08AtanH3 : Rat := ((144299833827934011476176591076867133759763324524655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G032082P08AtanH4 : Rat := ((13260483878782319592077807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P08AtanP1 : Rat := ((4188904108733481076681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G032082P08AtanP2 : Rat := ((17546917632164239455036602300945119001975761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G032082P08AtanP3 : Rat := ((73502355364980747621171154140497009013886353238787041344544329241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G032082P08AtanP4 : Rat := ((307894318389956279802930630838242077869132731443059666879085794721596258525021631529121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G032082P08AtanP5 : Rat := ((1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G032082P08AtanP6 : Rat := ((5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G032082P08AtanH6_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 6 0 = q11EdgeS005G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P08AtanH5_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 5 1 = q11EdgeS005G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4188904108733481076681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH6)) = q11EdgeS005G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 5 0 q11EdgeS005G032082P08AtanH6 q11EdgeS005G032082P08AtanH5 q11EdgeS005G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a573df368a3ed05a : q11EdgeS005G032082P08AtanH4 = N3.frac (13260483878782319592077807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanH4_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 4 2 = q11EdgeS005G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH4 = N3.frac (13260483878782319592077807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a573df368a3ed05a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4188904108733481076681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4188904108733481076681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH5) = N3.frac (-4188904108733481076681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4188904108733481076681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260483878782319592077807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH5)) = N3.frac (13260483878782319592077807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260483878782319592077807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260483878782319592077807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH5)) = q11EdgeS005G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 4 1 q11EdgeS005G032082P08AtanH5 q11EdgeS005G032082P08AtanH4 q11EdgeS005G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d72cb32c0aeb9ff : q11EdgeS005G032082P08AtanH3 = N3.frac (144299833827934011476176591076867133759763324524655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanH3_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 3 3 = q11EdgeS005G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH3 = N3.frac (144299833827934011476176591076867133759763324524655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d72cb32c0aeb9ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH4 = N3.frac (13260483878782319592077807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a573df368a3ed05a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4188904108733481076681 : Int) * (13260483878782319592077807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-55546895403625346569743908863555026596285318567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH4) = N3.frac (-55546895403625346569743908863555026596285318567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-55546895403625346569743908863555026596285318567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144299833827934011476176591076867133759763324524655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH4)) = N3.frac (144299833827934011476176591076867133759763324524655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144299833827934011476176591076867133759763324524655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144299833827934011476176591076867133759763324524655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH4)) = q11EdgeS005G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 3 2 q11EdgeS005G032082P08AtanH4 q11EdgeS005G032082P08AtanH3 q11EdgeS005G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50e392b8c87dfc17 : q11EdgeS005G032082P08AtanH2 = N3.frac (174486103579623340526384682794315582855077472335178021051431285383733593499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanH2_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 2 4 = q11EdgeS005G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH2 = N3.frac (174486103579623340526384682794315582855077472335178021051431285383733593499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50e392b8c87dfc17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH3 = N3.frac (144299833827934011476176591076867133759763324524655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d72cb32c0aeb9ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4188904108733481076681 : Int) * (144299833827934011476176591076867133759763324524655 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-86351166687341620472353955846670042368686691101651160521545708847152865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH3) = N3.frac (-86351166687341620472353955846670042368686691101651160521545708847152865) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-86351166687341620472353955846670042368686691101651160521545708847152865 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174486103579623340526384682794315582855077472335178021051431285383733593499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH3)) = N3.frac (174486103579623340526384682794315582855077472335178021051431285383733593499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174486103579623340526384682794315582855077472335178021051431285383733593499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174486103579623340526384682794315582855077472335178021051431285383733593499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH3)) = q11EdgeS005G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 2 3 q11EdgeS005G032082P08AtanH3 q11EdgeS005G032082P08AtanH2 q11EdgeS005G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed7918044fad19fa : q11EdgeS005G032082P08AtanH1 = N3.frac (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanH1_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 1 5 = q11EdgeS005G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH1 = N3.frac (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed7918044fad19fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH2 = N3.frac (174486103579623340526384682794315582855077472335178021051431285383733593499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50e392b8c87dfc17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4188904108733481076681 : Int) * (174486103579623340526384682794315582855077472335178021051431285383733593499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-730905556201579971343110296167116002494409641902121853689725356816252709064911888295315702096819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH2) = N3.frac (-730905556201579971343110296167116002494409641902121853689725356816252709064911888295315702096819) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-730905556201579971343110296167116002494409641902121853689725356816252709064911888295315702096819 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH2)) = N3.frac (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH2)) = q11EdgeS005G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 1 4 q11EdgeS005G032082P08AtanH2 q11EdgeS005G032082P08AtanH1 q11EdgeS005G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82e9a54c2e5cbefa : q11EdgeS005G032082P08AtanH0 = N3.frac (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanH0_exact : hsum (-q11EdgeS005G032082P08AtanDown ^ 2) 0 6 = q11EdgeS005G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge8 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (-4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P08AtanH0 = N3.frac (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82e9a54c2e5cbefa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P08AtanH1 = N3.frac (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed7918044fad19fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4188904108733481076681 : Int) * (351706955370748583623835471221808982906951836546945585187572139933850002044740778865493428642438221 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1473266710422671801278599018766518033816803773220753454954948860540555140360062544002115520703122976802097698508106224501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH1) = N3.frac (-1473266710422671801278599018766518033816803773220753454954948860540555140360062544002115520703122976802097698508106224501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1473266710422671801278599018766518033816803773220753454954948860540555140360062544002115520703122976802097698508106224501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH1)) = N3.frac (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P08AtanDown ^ 2)) * q11EdgeS005G032082P08AtanH1)) = q11EdgeS005G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P08AtanDown ^ 2) 0 5 q11EdgeS005G032082P08AtanH1 q11EdgeS005G032082P08AtanH0 q11EdgeS005G032082P08AtanH1_exact hBridge33
theorem q11EdgeS005G032082P08AtanP0_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e24e605d0197cf5 : q11EdgeS005G032082P08AtanP1 = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP1_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP1 = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e24e605d0197cf5
  have hBridge2 : q11EdgeS005G032082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP0 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4188904108733481076681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4188904108733481076681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP0 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 0 q11EdgeS005G032082P08AtanP0 q11EdgeS005G032082P08AtanP1 q11EdgeS005G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df6efdd2fb47754c : q11EdgeS005G032082P08AtanP2 = N3.frac (17546917632164239455036602300945119001975761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP2_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP2 = N3.frac (17546917632164239455036602300945119001975761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df6efdd2fb47754c
  have hBridge2 : q11EdgeS005G032082P08AtanP1 = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e24e605d0197cf5
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4188904108733481076681 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17546917632164239455036602300945119001975761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP1 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (17546917632164239455036602300945119001975761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17546917632164239455036602300945119001975761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17546917632164239455036602300945119001975761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP1 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 1 q11EdgeS005G032082P08AtanP1 q11EdgeS005G032082P08AtanP2 q11EdgeS005G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b419771aef9c77a : q11EdgeS005G032082P08AtanP3 = N3.frac (73502355364980747621171154140497009013886353238787041344544329241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP3_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP3 = N3.frac (73502355364980747621171154140497009013886353238787041344544329241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b419771aef9c77a
  have hBridge2 : q11EdgeS005G032082P08AtanP2 = N3.frac (17546917632164239455036602300945119001975761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df6efdd2fb47754c
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17546917632164239455036602300945119001975761 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (73502355364980747621171154140497009013886353238787041344544329241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP2 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (73502355364980747621171154140497009013886353238787041344544329241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73502355364980747621171154140497009013886353238787041344544329241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (73502355364980747621171154140497009013886353238787041344544329241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP2 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 2 q11EdgeS005G032082P08AtanP2 q11EdgeS005G032082P08AtanP3 q11EdgeS005G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b51f967d3fbcb30a : q11EdgeS005G032082P08AtanP4 = N3.frac (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP4_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP4 = N3.frac (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b51f967d3fbcb30a
  have hBridge2 : q11EdgeS005G032082P08AtanP3 = N3.frac (73502355364980747621171154140497009013886353238787041344544329241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b419771aef9c77a
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73502355364980747621171154140497009013886353238787041344544329241 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP3 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP3 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 3 q11EdgeS005G032082P08AtanP3 q11EdgeS005G032082P08AtanP4 q11EdgeS005G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1dc4ad5cf2d8997 : q11EdgeS005G032082P08AtanP5 = N3.frac (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP5_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP5 = N3.frac (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1dc4ad5cf2d8997
  have hBridge2 : q11EdgeS005G032082P08AtanP4 = N3.frac (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b51f967d3fbcb30a
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307894318389956279802930630838242077869132731443059666879085794721596258525021631529121 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP4 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP4 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 4 q11EdgeS005G032082P08AtanP4 q11EdgeS005G032082P08AtanP5 q11EdgeS005G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c731d5d017241185 : q11EdgeS005G032082P08AtanP6 = N3.frac (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanP6_exact : (q11EdgeS005G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P08AtanP6 = N3.frac (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c731d5d017241185
  have hBridge2 : q11EdgeS005G032082P08AtanP5 = N3.frac (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1dc4ad5cf2d8997
  have hBridge3 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64721743709 : Int) * (64721743709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4188904108733481076681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P08AtanDown ^ 2) = (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanDown) := pow_two q11EdgeS005G032082P08AtanDown
  have hBridge10 : (q11EdgeS005G032082P08AtanDown ^ 2) = N3.frac (4188904108733481076681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1289739775359382462563521300483714577090854325963863524753467852101136327406262103447111369801862927485527401 : Int) * (4188904108733481076681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P08AtanP5 * (q11EdgeS005G032082P08AtanDown ^ 2)) = N3.frac (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P08AtanP5 * (q11EdgeS005G032082P08AtanDown ^ 2)) = q11EdgeS005G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P08AtanDown ^ 2) 5 q11EdgeS005G032082P08AtanP5 q11EdgeS005G032082P08AtanP6 q11EdgeS005G032082P08AtanP5_exact hBridge19
def q11EdgeS005G032082P08AtanSeries : QI := ⟨((1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493 : Rat) / (6435 * 2 ^ 520)), ((1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G032082P08AtanShifted : QI := ⟨((639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557 : Rat) / (613689422607421875 * 2 ^ 520)), ((639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G032082P08AtanPositive : QI := ⟨((2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G032082P08AtanValue : QI := ⟨((-696552395983 : Rat) / 549755813888), ((-348276197991 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ce64a072ed516592 : q11EdgeS005G032082P08AtanSeries.lo = N3.frac (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_180e3a1f9d1aea14 : q11EdgeS005G032082P08AtanSeries.hi = N3.frac (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanSeries_exact : atser q11EdgeS005G032082P08AtanRatio = q11EdgeS005G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P08AtanRatio q11EdgeS005G032082P08AtanDown q11EdgeS005G032082P08AtanUp q11EdgeS005G032082P08AtanH0 q11EdgeS005G032082P08AtanP6 q11EdgeS005G032082P08AtanSeries
    q11EdgeS005G032082P08AtanDown_exact q11EdgeS005G032082P08AtanUp_exact q11EdgeS005G032082P08AtanH0_exact q11EdgeS005G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08AtanDown = N3.frac (64721743709) (1099511627776) := by simp only [q11EdgeS005G032082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P08AtanUp = N3.frac (32360871855) (549755813888) := by simp only [q11EdgeS005G032082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P08AtanH0 = N3.frac (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82e9a54c2e5cbefa
  have hBridge7 : q11EdgeS005G032082P08AtanP6 = N3.frac (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c731d5d017241185
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64721743709 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (64721743709 : Int) * (1276740422942597080078401391122724359759387563677244885396221432627080017757976328797672334352965103583969972428001902996619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (82632866436611031835686044462674033778198194803120561067845320479502683482366912742931664939752363778382341916236935620711454011519871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) = N3.frac (82632866436611031835686044462674033778198194803120561067845320479502683482366912742931664939752363778382341916236935620711454011519871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64721743709 : Int) * (5402596244199914092844401508898095157908834669370493386157262324147103688587786251583833033434605812058619010287126574130607636081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) = N3.frac (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat)) = N3.frac (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((82632866436611031835686044462674033778198194803120561067845320479502683482366912742931664939752363778382341916236935620711454011519871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) - ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat))) = N3.frac (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((82632866436611031835686044462674033778198194803120561067845320479502683482366912742931664939752363778382341916236935620711454011519871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (349665449480312817676892585274395397808469481857850825305749900512530526947427249922682636917802585379499761268278640632924376914872823164429 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1298661075191820431807510030518200266098509195291214403820608591077014136830711069392154212469204275157198232807141631617954887524739257346710804951670401895203 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) + ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat))) = N3.frac (1298661075191820431807510030518200266098509195291214403820608591077014136830711069392154212469204275157198232807141631617954887524739257346710804951670401895203) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((32360871855 : Int) * 1099511627776 - (64721743709 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P08AtanUp - q11EdgeS005G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1298661075191820431807510030518200266098509195291214403820608591077014136830711069392154212469204275157198232807141631617954887524739257346710804951670401895203 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) + ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P08AtanUp - q11EdgeS005G032082P08AtanDown)) = N3.frac (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P08AtanSeries.lo = N3.frac (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce64a072ed516592
  have hBridge52 : q11EdgeS005G032082P08AtanSeries.hi = N3.frac (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_180e3a1f9d1aea14
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) - ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat))) = q11EdgeS005G032082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanH0) + ((q11EdgeS005G032082P08AtanDown * q11EdgeS005G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P08AtanUp - q11EdgeS005G032082P08AtanDown)) = q11EdgeS005G032082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4f64639b56555f1 : q11EdgeS005G032082P08AtanShifted.lo = N3.frac (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d3d0a235921df5f : q11EdgeS005G032082P08AtanShifted.hi = N3.frac (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanShifted_exact : atanS q11EdgeS005G032082P08AtanReduced = q11EdgeS005G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P08AtanReduced q11EdgeS005G032082P08AtanRatio q11EdgeS005G032082P08AtanIndex q11EdgeS005G032082P08AtanSeries q11EdgeS005G032082P08AtanShifted
    q11EdgeS005G032082P08AtanIndex_exact q11EdgeS005G032082P08AtanRatio_exact q11EdgeS005G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P08AtanSeries.lo = N3.frac (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce64a072ed516592
  have hBridge9 : q11EdgeS005G032082P08AtanSeries.hi = N3.frac (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_180e3a1f9d1aea14
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1298661075191820085638715045008510765974849773639770573435821551804697084138309561986932534516226851701387684182582105913191231928885030751577659227575469110493 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G032082P08AtanSeries.lo) = N3.frac (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1298661075211908883728793440527140844272228220468706632868657680432792811865900336531459404234678444930411803641555117919721139143071465070207025067616379177763 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G032082P08AtanSeries.hi) = N3.frac (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P08AtanShifted.lo = N3.frac (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f64639b56555f1
  have hBridge21 : q11EdgeS005G032082P08AtanShifted.hi = N3.frac (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3d0a235921df5f
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G032082P08AtanSeries.lo) = q11EdgeS005G032082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G032082P08AtanSeries.hi) = q11EdgeS005G032082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4729fbe2df6e6d75 : q11EdgeS005G032082P08AtanPositive.lo = N3.frac (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2774c1c974e70b89 : q11EdgeS005G032082P08AtanPositive.hi = N3.frac (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P08AtanPositive_exact : atanP q11EdgeS005G032082P08AtanMagnitude = q11EdgeS005G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P08AtanMagnitude q11EdgeS005G032082P08AtanReduced q11EdgeS005G032082P08AtanShifted q11EdgeS005G032082P08AtanPositive
    q11EdgeS005G032082P08AtanReduced_exact q11EdgeS005G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08AtanMagnitude = N3.frac (7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2459913619230000000000 < (7847184612331331442569 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P08AtanShifted.lo = N3.frac (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f64639b56555f1
  have hBridge24 : q11EdgeS005G032082P08AtanShifted.hi = N3.frac (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3d0a235921df5f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (639879606516397992898809763434084212875298652880819277661130099143751572512208492698090011073777349050501026337116239585961801205099153015707051801930289648935565114818487219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P08AtanShifted.hi) = N3.frac (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (639879606514482175815999040276051742952919447322898361601067219125086459250313871144250724259696585240874180906109858353909111750258434399212086646059939128782146204596116557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P08AtanShifted.lo) = N3.frac (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P08AtanPositive.lo = N3.frac (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4729fbe2df6e6d75
  have hBridge46 : q11EdgeS005G032082P08AtanPositive.hi = N3.frac (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2774c1c974e70b89
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P08AtanShifted.hi) = q11EdgeS005G032082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P08AtanShifted.lo) = q11EdgeS005G032082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P08AtanValue_exact : atanI q11EdgeS005G032082P08AtanArgument = q11EdgeS005G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P08AtanArgument q11EdgeS005G032082P08AtanMagnitude q11EdgeS005G032082P08AtanPositive q11EdgeS005G032082P08AtanValue
    q11EdgeS005G032082P08AtanMagnitude_exact q11EdgeS005G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08AtanArgument = N3.frac (-7847184612331331442569) (2459913619230000000000) := by simp only [q11EdgeS005G032082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2459913619230000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-7847184612331331442569 : Int) * 1 < (0 : Int) * 2459913619230000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P08AtanPositive.lo = N3.frac (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4729fbe2df6e6d75
  have hBridge10 : q11EdgeS005G032082P08AtanPositive.hi = N3.frac (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2774c1c974e70b89
  have hBridge11 : (-q11EdgeS005G032082P08AtanPositive.hi) = N3.frac (-2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1393104791966 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 670510539227943065129049436457300595023482418686056901470145902956299102744788371308200945450452135858967979421278357422332203878994117313576954315501986683811838793793667072 rfl
  have hInt14 : (-2668887961837017385619242897985625301646624106802633946940873016182716695164805997776685150187362219637559430044213466044613754078740860901703465873821439143864784008943559603 : Int) * 1099511627776 < ((-1393104791966 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1435916316953224228224438133451259459427926737942655290562352092413562995241619704759183358961267189267627601814806548272099100708283133116239953188261469316188161206206332927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P08AtanPositive.hi)) = N3.frac (-1393104791966) 1099511627776 := root129_rdn_cert (-1393104791966 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P08AtanPositive.lo) = N3.frac (-2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-1393104791964 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 670546853869265887725729649719987333079123234264742886183845266396942187102578895138100112692147335757561994786558843989132252166820765950013036640820367989577543262157144063 rfl
  have hInt19 : (-2668887961835101568525900040546686995257477463395170230608553090380908020942748886245996552883349415447595663091148488186928086717719717756736344195014702371562280561202371661 : Int) * 1099511627776 ≤ (-1393104791964 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1435880002311901405627757920188572721372285922363969305848652728972919910883829180929284191719571989369033586449526061705299052420456484479803870862943088010422456737842855936 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P08AtanPositive.lo)) = N3.frac (-1393104791964) 1099511627776 := root129_rup_cert (-1393104791964 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P08AtanValue.lo = N3.frac (-696552395983) (549755813888) := by simp only [q11EdgeS005G032082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P08AtanValue.hi = N3.frac (-348276197991) (274877906944) := by simp only [q11EdgeS005G032082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1393104791966 : Int) * 549755813888 = (-696552395983 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P08AtanPositive.hi)) = q11EdgeS005G032082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1393104791964 : Int) * 274877906944 = (-348276197991 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P08AtanPositive.lo)) = q11EdgeS005G032082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P08 : EV := ⟨⟨((408255728465 : Rat) / 1099511627776), ((102063932117 : Rat) / 274877906944)⟩, ⟨((704473697987 : Rat) / 2199023255552), ((704473697989 : Rat) / 2199023255552)⟩, ⟨((-696552395983 : Rat) / 549755813888), ((-348276197991 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G032082P08AtU_exact : edge q11EdgeS005G032082P08U q11EdgeS005G032082Y = q11EdgeS005G032082P08 := by
  refine q11Edge082_exact q11EdgeS005G032082P08U q11EdgeS005G032082Y q11EdgeS005G032082P08LogArgument q11EdgeS005G032082P08AtanArgument q11EdgeS005G032082P08LogValue q11EdgeS005G032082P08AtanValue q11EdgeS005G032082P08
    q11EdgeS005G032082P08LogArgument_exact q11EdgeS005G032082P08AtanArgument_exact q11EdgeS005G032082P08LogValue_exact q11EdgeS005G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P08U = N3.frac (-7847184612331331442569) (5969507650572297845000) := by simp only [q11EdgeS005G032082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-7847184612331331442569 : Int) * 1 < (0 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P08LogValue.lo = N3.frac (704473697987) (1099511627776) := by simp only [q11EdgeS005G032082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P08LogValue.hi = N3.frac (704473697989) (1099511627776) := by simp only [q11EdgeS005G032082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (704473697987 : Int) * (2199023255552 : Int) = (704473697987 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) = N3.frac (704473697987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (704473697989 : Int) * (2199023255552 : Int) = (704473697989 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) = N3.frac (704473697989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P08AtanValue.lo = N3.frac (-696552395983) (549755813888) := by simp only [q11EdgeS005G032082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P08AtanValue.hi = N3.frac (-348276197991) (274877906944) := by simp only [q11EdgeS005G032082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((704473697989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1494549557563 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1494549557563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-7847184612331331442569 : Int) * (-1494549557563 : Int) * (13127086147804065243057293885440000 : Int) = (11728006290474973081454209494099347 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (11728006290474973081454209494099347) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-696552395983 : Int) * (22392000115659227011219456 : Int) = (-11691175800940704445640625 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.lo) = N3.frac (-11691175800940704445640625) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11728006290474973081454209494099347 : Int) * 22392000115659227011219456 + (-11691175800940704445640625 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (4874171388931494507241849494099347 : Int) * 13127086147804065243057293885440000 * 22392000115659227011219456 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.lo)) = N3.frac (4874171388931494507241849494099347) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((704473697987 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1494549557565 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1494549557565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-7847184612331331442569 : Int) * (-1494549557565 : Int) * (2625417229560813048611458777088000 : Int) = (2345601258098133490135774431396897 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (2345601258098133490135774431396897) (2625417229560813048611458777088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-348276197991 : Int) * (11196000057829613505609728 : Int) = (-5845587900461960050265625 : Int) * 5213543799626461 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.hi) = N3.frac (-5845587900461960050265625) (11196000057829613505609728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2625417229560813048611458777088000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2345601258098133490135774431396897 : Int) * 11196000057829613505609728 + (-5845587900461960050265625 : Int) * 2625417229560813048611458777088000) * (2625417229560813048611458777088000 : Int) = (974834277791405706188686431396897 : Int) * 2625417229560813048611458777088000 * 11196000057829613505609728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.hi)) = N3.frac (974834277791405706188686431396897) (2625417229560813048611458777088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (408255728465 : Int) * 13127086147804065243057293885440000 ≤ (4874171388931494507241849494099347 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4874171388931494507241849494099347 : Int) * 1099511627776 < ((408255728465 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.lo))) = N3.frac (408255728465) 1099511627776 := root129_rdn_cert (408255728465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2625417229560813048611458777088000 : Nat) := by decide +kernel
  have hInt83 : ((408255728468 : Int)-1) * 2625417229560813048611458777088000 < (974834277791405706188686431396897 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (974834277791405706188686431396897 : Int) * 1099511627776 ≤ (408255728468 : Int) * 2625417229560813048611458777088000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.hi))) = N3.frac (408255728468) 1099511627776 := root129_rup_cert (408255728468 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P08.g.lo = N3.frac (408255728465) (1099511627776) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (408255728465 : Int) * 1099511627776 = (408255728465 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.lo))) = q11EdgeS005G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P08.g.hi = N3.frac (102063932117) (274877906944) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (408255728468 : Int) * 274877906944 = (102063932117 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P08AtanValue.hi))) = q11EdgeS005G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P08.l.lo = N3.frac (704473697987) (2199023255552) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (704473697987 : Int) * 2199023255552 = (704473697987 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.lo) = q11EdgeS005G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P08.l.hi = N3.frac (704473697989) (2199023255552) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (704473697989 : Int) * 2199023255552 = (704473697989 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P08LogValue.hi) = q11EdgeS005G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P08.a.lo = N3.frac (-696552395983) (549755813888) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-696552395983 : Int) * 549755813888 = (-696552395983 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P08AtanValue.lo = q11EdgeS005G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P08.a.hi = N3.frac (-348276197991) (274877906944) := by simp only [q11EdgeS005G032082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-348276197991 : Int) * 274877906944 = (-348276197991 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P08AtanValue.hi = q11EdgeS005G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P08_exact : edge (q11EdgeS005G032082X - pinnedEdge 8) q11EdgeS005G032082Y = q11EdgeS005G032082P08 := by
  rw [q11EdgeS005G032082P08U_exact]
  exact q11EdgeS005G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
