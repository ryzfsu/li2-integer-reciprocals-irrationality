/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.Edges08_08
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

def q11EdgeS005G021082PE : List EV := [q11EdgeS005G021082P00, q11EdgeS005G021082P01, q11EdgeS005G021082P02, q11EdgeS005G021082P03, q11EdgeS005G021082P04, q11EdgeS005G021082P05, q11EdgeS005G021082P06, q11EdgeS005G021082P07, q11EdgeS005G021082P08]
def q11EdgeS005G021082FE : List EV := [q11EdgeS005G021082F00, q11EdgeS005G021082F01, q11EdgeS005G021082F02, q11EdgeS005G021082F03, q11EdgeS005G021082F04]
theorem q11EdgeS005G021082PE_exact : q11PEdges q11EdgeS005G021082X q11EdgeS005G021082Y = q11EdgeS005G021082PE := by
  change [edge (q11EdgeS005G021082X - pinnedEdge 0) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 1) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 2) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 3) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 4) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 5) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 6) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 7) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X - pinnedEdge 8) q11EdgeS005G021082Y] = q11EdgeS005G021082PE
  rw [q11EdgeS005G021082P00_exact, q11EdgeS005G021082P01_exact, q11EdgeS005G021082P02_exact, q11EdgeS005G021082P03_exact, q11EdgeS005G021082P04_exact, q11EdgeS005G021082P05_exact, q11EdgeS005G021082P06_exact, q11EdgeS005G021082P07_exact, q11EdgeS005G021082P08_exact]
  rfl
theorem q11EdgeS005G021082FE_exact : q11FEdges q11EdgeS005G021082X q11EdgeS005G021082Y = q11EdgeS005G021082FE := by
  change [edge (q11EdgeS005G021082X + frequencyEdge 0) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X + frequencyEdge 1) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X + frequencyEdge 2) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X + frequencyEdge 3) q11EdgeS005G021082Y, edge (q11EdgeS005G021082X + frequencyEdge 4) q11EdgeS005G021082Y] = q11EdgeS005G021082FE
  rw [q11EdgeS005G021082F00_exact, q11EdgeS005G021082F01_exact, q11EdgeS005G021082F02_exact, q11EdgeS005G021082F03_exact, q11EdgeS005G021082F04_exact]
  rfl
def q11EdgeS005G021082W : QI := ⟨((-231465331601177528665043948550085464000343458899209 : Rat) / 85079830925096606299586560000000000000000000000000), ((-3558779471839739747710368149974556926068631101090901 : Rat) / 1308102400473360321856143360000000000000000000000000)⟩
def q11EdgeS005G021082D : QI := ⟨((2520050413533417312823179773939869139431477659 : Rat) / 892997905389813979720460533760000000000000000), ((2520050416697188421361247615751068999050286861 : Rat) / 892997905389813979720460533760000000000000000)⟩
theorem q11EdgeS005G021082WCore_exact : q11WIcore q11EdgeS005G021082X q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 = q11EdgeS005G021082W := by
  exact q11WICore082_exact q11EdgeS005G021082X q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G021082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G021082X = (Li2Lean.P0.Q11Data.N3.frac (8879353122570142739161) (25989659636683470445000)) := by unfold q11EdgeS005G021082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G021082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10147518165) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5073759081) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G021082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (468384409) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (3747075275) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G021082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8473028585) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (16946057173) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G021082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26934498713) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6733624679) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G021082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31525809513) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (31525809517) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G021082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29013519525) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (29013519529) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G021082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18204357477) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2275544685) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G021082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-817796015) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-817795945) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G021082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30874933855) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-15437466925) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G021082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1761450413) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (14091603317) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G021082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (268145903201) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (536291806407) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G021082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1542580284527) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1542580284533) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G021082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2904504431613) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2904504431619) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G021082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (567498550297) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (2269994201227) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G021082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14931672841) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-29863345679) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G021082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-199888690599) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-199888690597) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G021082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-287731646733) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-287731646655) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G021082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0019 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0020 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0021 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0022 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0023 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0024 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0025 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0026 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0027 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0028 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0029 : ((1 : Int) * (1)) * (2) = (1) * (1) * (2) := by decide +kernel
      have hN3W0030 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (2) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := Li2Lean.P0.Q11Data.N3.div hN3W0025 hN3W0028 hN3W0026 hN3W0027 hN3W0029
      have hN3W0031 : ((1 : Rat) / (2 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [hN3W0023, hN3W0024]; exact hN3W0030
      have hN3W0032 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((-10147518165 : Int) * (549755813888) - (-15437466925) * (1099511627776)) * (1099511627776) = (20727415685) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-10147518165) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-15437466925) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20727415685) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((-5073759081 : Int) * (1099511627776) - (-30874933855) * (549755813888)) * (1099511627776) = (20727415693) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-5073759081) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-30874933855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20727415693) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20727415685) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20727415693) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-14931672841 : Int) * (549755813888) - (-199888690597) * (549755813888)) * (137438953472) = (46239254439) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-14931672841) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-199888690597) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (46239254439) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-29863345679 : Int) * (549755813888) - (-199888690599) * (1099511627776)) * (1099511627776) = (369914035519) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-29863345679) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-199888690599) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (369914035519) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (46239254439) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (369914035519) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((20727415685 : Int) * (137438953472) + (46239254439) * (1099511627776)) * (1099511627776) = (390641451197) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (20727415685) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (46239254439) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (390641451197) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((20727415693 : Int) * (1099511627776) + (369914035519) * (1099511627776)) * (274877906944) = (97660362803) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (20727415693) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (369914035519) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (97660362803) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (390641451197) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (97660362803) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((8879353122570142739161 : Int) * (1257187716482548928405104471)) * (13626066671597503352668160000000000000000000000000) = (11163013676006148134266541979406100004150307888831) * (25989659636683470445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (8879353122570142739161) (25989659636683470445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11163013676006148134266541979406100004150307888831) (13626066671597503352668160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (41542886193894827294720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((8879353122570142739161 : Int) * (157148464642155793327314923)) * (41542886193894827294720000000000000000000000000) = (34033578298229992984812311977975120547329068283) * (25989659636683470445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (8879353122570142739161) (25989659636683470445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (34033578298229992984812311977975120547329068283) (41542886193894827294720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (25989659636683470445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (25989659636683470445000) ≤ (8879353122570142739161) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (8879353122570142739161) (25989659636683470445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11163013676006148134266541979406100004150307888831) (13626066671597503352668160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34033578298229992984812311977975120547329068283) (41542886193894827294720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
      have hN3W0080 : (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1) (2)), (Li2Lean.P0.Q11Data.N3.frac (1) (2))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031]; rfl
      have hN3W0081 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0082 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0083 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0084 : ((1 : Int) * (693147180559945309417)) * (2000000000000000000000) = (693147180559945309417) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0085 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0081  hN3W0082 hN3W0083 hN3W0084
      have hN3W0086 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0087 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0088 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0089 : ((1 : Int) * (346573590279972654709)) * (1000000000000000000000) = (346573590279972654709) * (2) * (500000000000000000000) := by decide +kernel
      have hN3W0090 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0086  hN3W0087 hN3W0088 hN3W0089
      have hN3W0091 : (0 : Int) < 1 := by decide +kernel
      have hN3W0092 : (0 : Int) < (2) := by decide +kernel
      have hN3W0093 : (0 : Int) * (2) ≤ (1) * 1 := by decide +kernel
      have hN3W0094 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0091 hN3W0092 hN3W0093
      have hN3W0095 : (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031, hN3W0020]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0094]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0085, hN3W0090]
      have hN3W0096 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0097 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0098 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0099 : ((1 : Int) * (2000000000000000000000) + (693147180559945309417) * (2)) * (2000000000000000000000) = (1693147180559945309417) * (2) * (2000000000000000000000) := by decide +kernel
      have hN3W0100 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0096  hN3W0097 hN3W0098 hN3W0099
      have hN3W0101 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0102 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0104 : ((1 : Int) * (1000000000000000000000) + (346573590279972654709) * (2)) * (1000000000000000000000) = (846573590279972654709) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0105 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0101  hN3W0102 hN3W0103 hN3W0104
      have hN3W0106 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0080, hN3W0095]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0100, hN3W0105]
      have hN3W0107 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((1761450413 : Int) * (1099511627776) - (-29863345679) * (137438953472)) * (1099511627776) = (43954948983) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (1761450413) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-29863345679) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (43954948983) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((14091603317 : Int) * (549755813888) - (-14931672841) * (1099511627776)) * (1099511627776) = (43954948999) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (14091603317) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-14931672841) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (43954948999) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43954948983) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (43954948999) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((11163013676006148134266541979406100004150307888831 : Int) * (1099511627776) + (43954948983) * (13626066671597503352668160000000000000000000000000)) * (13626066671597503352668160000000000000000000000000) = (11707740125694085040475230385127287595703042263831) * (13626066671597503352668160000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (11163013676006148134266541979406100004150307888831) (13626066671597503352668160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (43954948983) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11707740125694085040475230385127287595703042263831) (13626066671597503352668160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (41542886193894827294720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (20771443096947413647360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((34033578298229992984812311977975120547329068283 : Int) * (1099511627776) + (43954948999) * (41542886193894827294720000000000000000000000000)) * (20771443096947413647360000000000000000000000000) = (17847164834917164591963854368593568803327620079) * (41542886193894827294720000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (34033578298229992984812311977975120547329068283) (41542886193894827294720000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (43954948999) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17847164834917164591963854368593568803327620079) (20771443096947413647360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11707740125694085040475230385127287595703042263831) (13626066671597503352668160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17847164834917164591963854368593568803327620079) (20771443096947413647360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((11707740125694085040475230385127287595703042263831 : Int) * (2000000000000000000000) + (1693147180559945309417) * (13626066671597503352668160000000000000000000000000)) * (13626066671597503352668160000000000000000000000000) = (23243208309262660548062718345268921457565073623831) * (13626066671597503352668160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (11707740125694085040475230385127287595703042263831) (13626066671597503352668160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (23243208309262660548062718345268921457565073623831) (13626066671597503352668160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (20771443096947413647360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (20771443096947413647360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((17847164834917164591963854368593568803327620079 : Int) * (1000000000000000000000) + (846573590279972654709) * (20771443096947413647360000000000000000000000000)) * (20771443096947413647360000000000000000000000000) = (35431719992796090670613703444016484372745860079) * (20771443096947413647360000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (17847164834917164591963854368593568803327620079) (20771443096947413647360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35431719992796090670613703444016484372745860079) (20771443096947413647360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23243208309262660548062718345268921457565073623831) (13626066671597503352668160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35431719992796090670613703444016484372745860079) (20771443096947413647360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
      have hN3W0140 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 0 0 = (28 : Nat) := by decide +kernel
      have hN3W0141 : (28 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (28) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (28)
      have hN3W0142 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0143 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0144 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0145 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0146 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0147 : ((28 : Int) * (1)) * (750000000000) = (7) * (1) * (3000000000000) := by decide +kernel
      have hN3W0148 : (Li2Lean.P0.Q11Data.N3.frac (28) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0143 hN3W0146 hN3W0144 hN3W0145 hN3W0147
      have hN3W0149 : ((28 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := by rw [hN3W0141, hN3W0142]; exact hN3W0148
      have hN3W0150 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0151 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0152 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0153 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0154 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0155 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0156 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0157 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0152 hN3W0155 hN3W0153 hN3W0154 hN3W0156
      have hN3W0158 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0150, hN3W0151]; exact hN3W0157
      have hN3W0159 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0160 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0161 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0162 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0163 : ((7 : Int) * (8)) * (93750000000) = (7) * (750000000000) * (1) := by decide +kernel
      have hN3W0164 : (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0159 hN3W0162 hN3W0160 hN3W0161 hN3W0163
      have hN3W0165 : (Li2Lean.P0.Q11Data.q11RhoPQ 0) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0140]; change ((28 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0149, hN3W0158]; exact hN3W0164
      have hN3W0166 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((-10147518165 : Int) * (1099511627776) - (3747075275) * (1099511627776)) * (34359738368) = (-434206045) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-10147518165) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3747075275) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-434206045) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((-5073759081 : Int) * (137438953472) - (468384409) * (549755813888)) * (549755813888) = (-6947296717) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-5073759081) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (468384409) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-6947296717) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-434206045) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-6947296717) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-434206045)) * (644245094400000000000) = (-607888463) * (93750000000) * (34359738368) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-434206045) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-6947296717)) * (51539607552000000000000) = (-48631077019) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6947296717) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
      have hN3W0192 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 1 0 = (0 : Nat) := by decide +kernel
      have hN3W0193 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0194 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0195 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0196 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0197 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0198 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0199 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0200 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0195 hN3W0198 hN3W0196 hN3W0197 hN3W0199
      have hN3W0201 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0193, hN3W0194]; exact hN3W0200
      have hN3W0202 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0203 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0204 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0205 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0206 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0207 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0208 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0209 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0204 hN3W0207 hN3W0205 hN3W0206 hN3W0208
      have hN3W0210 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0202, hN3W0203]; exact hN3W0209
      have hN3W0211 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0212 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0213 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0214 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0215 : ((0 : Int) * (8)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0216 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0211 hN3W0214 hN3W0212 hN3W0213 hN3W0215
      have hN3W0217 : (Li2Lean.P0.Q11Data.q11RhoPQ 1) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0192]; change ((0 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0201, hN3W0210]; exact hN3W0216
      have hN3W0218 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((468384409 : Int) * (1099511627776) - (16946057173) * (137438953472)) * (1099511627776) = (-13198981901) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (468384409) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (16946057173) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-13198981901) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((3747075275 : Int) * (549755813888) - (8473028585) * (1099511627776)) * (1099511627776) = (-13198981895) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (3747075275) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8473028585) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-13198981895) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13198981901) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-13198981895) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-13198981901)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-13198981901) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-13198981895)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-13198981895) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
      have hN3W0244 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 2 0 = (107702656325 : Nat) := by decide +kernel
      have hN3W0245 : (107702656325 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (107702656325)
      have hN3W0246 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0247 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0248 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0249 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0250 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0251 : ((107702656325 : Int) * (1)) * (120000000000) = (4308106253) * (1) * (3000000000000) := by decide +kernel
      have hN3W0252 : (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0247 hN3W0250 hN3W0248 hN3W0249 hN3W0251
      have hN3W0253 : ((107702656325 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := by rw [hN3W0245, hN3W0246]; exact hN3W0252
      have hN3W0254 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0255 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0256 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0257 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0258 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0259 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0260 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0261 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0256 hN3W0259 hN3W0257 hN3W0258 hN3W0260
      have hN3W0262 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0254, hN3W0255]; exact hN3W0261
      have hN3W0263 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0264 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0265 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0266 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0267 : ((4308106253 : Int) * (8)) * (15000000000) = (4308106253) * (120000000000) * (1) := by decide +kernel
      have hN3W0268 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0263 hN3W0266 hN3W0264 hN3W0265 hN3W0267
      have hN3W0269 : (Li2Lean.P0.Q11Data.q11RhoPQ 2) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0244]; change ((107702656325 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0253, hN3W0262]; exact hN3W0268
      have hN3W0270 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((8473028585 : Int) * (274877906944) - (6733624679) * (549755813888)) * (549755813888) = (-4994220773) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (8473028585) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (6733624679) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-4994220773) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((16946057173 : Int) * (1099511627776) - (26934498713) * (1099511627776)) * (274877906944) = (-2497110385) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (16946057173) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (26934498713) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2497110385) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4994220773) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-2497110385) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-4994220773)) * (8246337208320000000000) = (-21515633741023793569) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4994220773) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-21515633741023793569) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-2497110385)) * (824633720832000000000) = (-2151563372809947481) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2497110385) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-2151563372809947481) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21515633741023793569) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2151563372809947481) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
      have hN3W0296 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 3 0 = (206939134529 : Nat) := by decide +kernel
      have hN3W0297 : (206939134529 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (206939134529)
      have hN3W0298 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0299 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0300 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0301 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0302 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0303 : ((206939134529 : Int) * (1)) * (3000000000000) = (206939134529) * (1) * (3000000000000) := by decide +kernel
      have hN3W0304 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0299 hN3W0302 hN3W0300 hN3W0301 hN3W0303
      have hN3W0305 : ((206939134529 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := by rw [hN3W0297, hN3W0298]; exact hN3W0304
      have hN3W0306 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0307 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0308 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0309 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0310 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0311 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0312 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0313 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0308 hN3W0311 hN3W0309 hN3W0310 hN3W0312
      have hN3W0314 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0306, hN3W0307]; exact hN3W0313
      have hN3W0315 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0316 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0317 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0318 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0319 : ((206939134529 : Int) * (8)) * (375000000000) = (206939134529) * (3000000000000) * (1) := by decide +kernel
      have hN3W0320 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0315 hN3W0318 hN3W0316 hN3W0317 hN3W0319
      have hN3W0321 : (Li2Lean.P0.Q11Data.q11RhoPQ 3) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0296]; change ((206939134529 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0305, hN3W0314]; exact hN3W0320
      have hN3W0322 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((26934498713 : Int) * (1099511627776) - (31525809517) * (1099511627776)) * (274877906944) = (-1147827701) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (26934498713) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (31525809517) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1147827701) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((6733624679 : Int) * (1099511627776) - (31525809513) * (274877906944)) * (1099511627776) = (-4591310797) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (6733624679) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (31525809513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4591310797) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1147827701) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-4591310797) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-1147827701)) * (103079215104000000000000) = (-237530471033351787829) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1147827701) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-237530471033351787829) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-4591310797)) * (412316860416000000000000) = (-950121882684833209613) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4591310797) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-950121882684833209613) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-237530471033351787829) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-950121882684833209613) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
      have hN3W0348 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 4 0 = (260854191850 : Nat) := by decide +kernel
      have hN3W0349 : (260854191850 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (260854191850)
      have hN3W0350 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0351 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0352 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0353 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0354 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0355 : ((260854191850 : Int) * (1)) * (60000000000) = (5217083837) * (1) * (3000000000000) := by decide +kernel
      have hN3W0356 : (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0351 hN3W0354 hN3W0352 hN3W0353 hN3W0355
      have hN3W0357 : ((260854191850 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := by rw [hN3W0349, hN3W0350]; exact hN3W0356
      have hN3W0358 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0359 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0360 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0361 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0362 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0363 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0364 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0365 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0360 hN3W0363 hN3W0361 hN3W0362 hN3W0364
      have hN3W0366 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0358, hN3W0359]; exact hN3W0365
      have hN3W0367 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0368 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0369 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0370 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0371 : ((5217083837 : Int) * (8)) * (7500000000) = (5217083837) * (60000000000) * (1) := by decide +kernel
      have hN3W0372 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0367 hN3W0370 hN3W0368 hN3W0369 hN3W0371
      have hN3W0373 : (Li2Lean.P0.Q11Data.q11RhoPQ 4) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0348]; change ((260854191850 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0357, hN3W0366]; exact hN3W0372
      have hN3W0374 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((31525809513 : Int) * (1099511627776) - (29013519529) * (1099511627776)) * (17179869184) = (39254531) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (31525809513) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (29013519529) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39254531) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((31525809517 : Int) * (1099511627776) - (29013519525) * (1099511627776)) * (137438953472) = (314036249) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (31525809517) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (29013519525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (314036249) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39254531) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (314036249) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (128849018880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (39254531)) * (128849018880000000000) = (204794179209115447) * (7500000000) * (17179869184) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (39254531) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (204794179209115447) (128849018880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (314036249)) * (1030792151040000000000) = (1638353438890007413) * (7500000000) * (137438953472) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (314036249) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1638353438890007413) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (204794179209115447) (128849018880000000000)), (Li2Lean.P0.Q11Data.N3.frac (1638353438890007413) (1030792151040000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
      have hN3W0400 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 5 0 = (321658806124 : Nat) := by decide +kernel
      have hN3W0401 : (321658806124 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (321658806124)
      have hN3W0402 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0403 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0404 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0405 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0406 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0407 : ((321658806124 : Int) * (1)) * (750000000000) = (80414701531) * (1) * (3000000000000) := by decide +kernel
      have hN3W0408 : (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0403 hN3W0406 hN3W0404 hN3W0405 hN3W0407
      have hN3W0409 : ((321658806124 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := by rw [hN3W0401, hN3W0402]; exact hN3W0408
      have hN3W0410 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0411 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0412 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0413 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0414 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0415 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0416 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0417 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0412 hN3W0415 hN3W0413 hN3W0414 hN3W0416
      have hN3W0418 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0410, hN3W0411]; exact hN3W0417
      have hN3W0419 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0420 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0421 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0422 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0423 : ((80414701531 : Int) * (8)) * (93750000000) = (80414701531) * (750000000000) * (1) := by decide +kernel
      have hN3W0424 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0419 hN3W0422 hN3W0420 hN3W0421 hN3W0423
      have hN3W0425 : (Li2Lean.P0.Q11Data.q11RhoPQ 5) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0400]; change ((321658806124 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0409, hN3W0418]; exact hN3W0424
      have hN3W0426 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((29013519525 : Int) * (137438953472) - (2275544685) * (1099511627776)) * (1099511627776) = (10809162045) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (29013519525) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2275544685) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (10809162045) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((29013519529 : Int) * (1099511627776) - (18204357477) * (1099511627776)) * (274877906944) = (2702290513) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (29013519529) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (18204357477) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2702290513) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10809162045) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2702290513) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10809162045)) * (6871947673600000000000) = (57947702643259239393) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10809162045) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (57947702643259239393) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2702290513)) * (25769803776000000000000) = (217303885052947875403) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2702290513) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (217303885052947875403) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57947702643259239393) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (217303885052947875403) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
      have hN3W0452 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 6 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0453 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0454 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0455 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0456 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0457 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0458 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0459 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0460 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0455 hN3W0458 hN3W0456 hN3W0457 hN3W0459
      have hN3W0461 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0453, hN3W0454]; exact hN3W0460
      have hN3W0462 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0463 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0464 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0465 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0466 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0467 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0468 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0469 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0464 hN3W0467 hN3W0465 hN3W0466 hN3W0468
      have hN3W0470 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0462, hN3W0463]; exact hN3W0469
      have hN3W0471 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0472 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0473 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0474 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0475 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0476 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0471 hN3W0474 hN3W0472 hN3W0473 hN3W0475
      have hN3W0477 : (Li2Lean.P0.Q11Data.q11RhoPQ 6) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0452]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0461, hN3W0470]; exact hN3W0476
      have hN3W0478 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((18204357477 : Int) * (549755813888) - (-817795945) * (1099511627776)) * (1099511627776) = (19839949367) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (18204357477) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-817795945) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19839949367) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((2275544685 : Int) * (549755813888) - (-817796015) * (137438953472)) * (549755813888) = (9919974755) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (2275544685) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-817796015) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (9919974755) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19839949367) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9919974755) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (19839949367)) * (103079215104000000000000) = (1859995253136410050633) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19839949367) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1859995253136410050633) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (9919974755)) * (10307921510400000000000) = (185999526654266005049) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9919974755) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (185999526654266005049) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1859995253136410050633) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (185999526654266005049) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
      have hN3W0504 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 7 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0505 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0506 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0507 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0508 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0509 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0510 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0511 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0512 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0507 hN3W0510 hN3W0508 hN3W0509 hN3W0511
      have hN3W0513 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0505, hN3W0506]; exact hN3W0512
      have hN3W0514 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0515 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0516 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0517 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0518 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0519 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0520 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0521 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0516 hN3W0519 hN3W0517 hN3W0518 hN3W0520
      have hN3W0522 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0514, hN3W0515]; exact hN3W0521
      have hN3W0523 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0524 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0525 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0526 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0527 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0528 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0523 hN3W0526 hN3W0524 hN3W0525 hN3W0527
      have hN3W0529 : (Li2Lean.P0.Q11Data.q11RhoPQ 7) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0504]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0513, hN3W0522]; exact hN3W0528
      have hN3W0530 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-817796015 : Int) * (549755813888) - (-15437466925) * (549755813888)) * (274877906944) = (7309835455) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-817796015) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-15437466925) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7309835455) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-817795945 : Int) * (1099511627776) - (-30874933855) * (549755813888)) * (1099511627776) = (29239341965) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-817795945) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-30874933855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29239341965) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7309835455) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (29239341965) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (7309835455)) * (5153960755200000000000) = (137059414779788032909) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7309835455) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (137059414779788032909) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (29239341965)) * (20615843020800000000000) = (548237661837902131607) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (29239341965) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (548237661837902131607) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (137059414779788032909) (5153960755200000000000)), (Li2Lean.P0.Q11Data.N3.frac (548237661837902131607) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
      have hN3W0556 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 0 0 = (2334546252656 : Nat) := by decide +kernel
      have hN3W0557 : (2334546252656 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2334546252656)
      have hN3W0558 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0559 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0560 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0561 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0562 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0563 : ((2334546252656 : Int) * (1)) * (187500000000) = (145909140791) * (1) * (3000000000000) := by decide +kernel
      have hN3W0564 : (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0559 hN3W0562 hN3W0560 hN3W0561 hN3W0563
      have hN3W0565 : ((2334546252656 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [hN3W0557, hN3W0558]; exact hN3W0564
      have hN3W0566 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0567 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0568 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0569 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0570 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0571 : ((145909140791 : Int) * (1)) * (187500000000) = (145909140791) * (187500000000) * (1) := by decide +kernel
      have hN3W0572 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0567 hN3W0570 hN3W0568 hN3W0569 hN3W0571
      have hN3W0573 : (Li2Lean.P0.Q11Data.q11RhoFQ 0) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0556]; change ((2334546252656 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0565, hN3W0566]; exact hN3W0572
      have hN3W0574 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((268145903201 : Int) * (1099511627776) - (14091603317) * (549755813888)) * (1099511627776) = (522200203085) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (268145903201) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (14091603317) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (522200203085) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((536291806407 : Int) * (137438953472) - (1761450413) * (1099511627776)) * (1099511627776) = (522200203103) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (536291806407) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1761450413) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (522200203103) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (522200203085) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (522200203103) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (522200203085)) * (41231686041600000000000) = (15238756590603611508047) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (522200203085) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (522200203103)) * (206158430208000000000000) = (76193782955644422074473) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (522200203103) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
      have hN3W0600 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 1 0 = (652078675810 : Nat) := by decide +kernel
      have hN3W0601 : (652078675810 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (652078675810)
      have hN3W0602 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0603 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0604 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0605 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0606 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0607 : ((652078675810 : Int) * (1)) * (300000000000) = (65207867581) * (1) * (3000000000000) := by decide +kernel
      have hN3W0608 : (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0603 hN3W0606 hN3W0604 hN3W0605 hN3W0607
      have hN3W0609 : ((652078675810 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [hN3W0601, hN3W0602]; exact hN3W0608
      have hN3W0610 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0611 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0612 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0613 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0614 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0615 : ((65207867581 : Int) * (1)) * (300000000000) = (65207867581) * (300000000000) * (1) := by decide +kernel
      have hN3W0616 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0611 hN3W0614 hN3W0612 hN3W0613 hN3W0615
      have hN3W0617 : (Li2Lean.P0.Q11Data.q11RhoFQ 1) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0600]; change ((652078675810 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0609, hN3W0610]; exact hN3W0616
      have hN3W0618 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1542580284527 : Int) * (1099511627776) - (536291806407) * (1099511627776)) * (137438953472) = (125786059765) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1542580284527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (536291806407) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (125786059765) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1542580284533 : Int) * (549755813888) - (268145903201) * (1099511627776)) * (1099511627776) = (1006288478131) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1542580284533) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (268145903201) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1006288478131) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (125786059765) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (1006288478131) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (125786059765)) * (8246337208320000000000) = (1640448145738374395693) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (125786059765) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1640448145738374395693) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1006288478131)) * (329853488332800000000000) = (65617925830252262371111) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1006288478131) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (65617925830252262371111) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1640448145738374395693) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (65617925830252262371111) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
      have hN3W0644 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 2 0 = (13375071534 : Nat) := by decide +kernel
      have hN3W0645 : (13375071534 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (13375071534)
      have hN3W0646 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0647 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0648 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0649 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0650 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0651 : ((13375071534 : Int) * (1)) * (500000000000) = (2229178589) * (1) * (3000000000000) := by decide +kernel
      have hN3W0652 : (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0647 hN3W0650 hN3W0648 hN3W0649 hN3W0651
      have hN3W0653 : ((13375071534 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [hN3W0645, hN3W0646]; exact hN3W0652
      have hN3W0654 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0655 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0656 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0657 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0658 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0659 : ((2229178589 : Int) * (1)) * (500000000000) = (2229178589) * (500000000000) * (1) := by decide +kernel
      have hN3W0660 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0655 hN3W0658 hN3W0656 hN3W0657 hN3W0659
      have hN3W0661 : (Li2Lean.P0.Q11Data.q11RhoFQ 2) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0644]; change ((13375071534 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0653, hN3W0654]; exact hN3W0660
      have hN3W0662 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2904504431613 : Int) * (1099511627776) - (1542580284533) * (1099511627776)) * (137438953472) = (170240518385) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2904504431613) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1542580284533) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (170240518385) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2904504431619 : Int) * (1099511627776) - (1542580284527) * (1099511627776)) * (274877906944) = (340481036773) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2904504431619) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1542580284527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (340481036773) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (170240518385) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (340481036773) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (170240518385)) * (13743895347200000000000) = (75899303712820571753) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (170240518385) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (75899303712820571753) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (340481036773)) * (137438953472000000000000) = (758993037134893253297) * (500000000000) * (274877906944) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (340481036773) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (758993037134893253297) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (75899303712820571753) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (758993037134893253297) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
      have hN3W0688 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 3 0 = (0 : Nat) := by decide +kernel
      have hN3W0689 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0690 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0691 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0692 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0693 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0694 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0695 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0696 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0691 hN3W0694 hN3W0692 hN3W0693 hN3W0695
      have hN3W0697 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0689, hN3W0690]; exact hN3W0696
      have hN3W0698 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0699 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0700 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0701 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0702 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0703 : ((0 : Int) * (1)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0704 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0699 hN3W0702 hN3W0700 hN3W0701 hN3W0703
      have hN3W0705 : (Li2Lean.P0.Q11Data.q11RhoFQ 3) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0688]; change ((0 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0697, hN3W0698]; exact hN3W0704
      have hN3W0706 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((567498550297 : Int) * (1099511627776) - (2904504431619) * (137438953472)) * (1099511627776) = (1635483970757) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (567498550297) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2904504431619) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1635483970757) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2269994201227 : Int) * (1099511627776) - (2904504431613) * (549755813888)) * (1099511627776) = (1635483970841) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2269994201227) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2904504431613) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1635483970841) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1635483970757) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1635483970841) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1635483970757)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1635483970757) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1635483970841)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1635483970841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (20771443096947413647360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (41542886193894827294720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((390641451197 : Int) * (20771443096947413647360000000000000000000000000) - (35431719992796090670613703444016484372745860079) * (1099511627776)) * (41542886193894827294720000000000000000000000000) = (-56103820405651689759716113830531652674935079533) * (1099511627776) * (20771443096947413647360000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (390641451197) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (35431719992796090670613703444016484372745860079) (20771443096947413647360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-56103820405651689759716113830531652674935079533) (41542886193894827294720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((97660362803 : Int) * (13626066671597503352668160000000000000000000000000) - (23243208309262660548062718345268921457565073623831) * (274877906944)) * (13626066671597503352668160000000000000000000000000) = (-18402053086856286777669675099314407907760386123831) * (274877906944) * (13626066671597503352668160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (97660362803) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (23243208309262660548062718345268921457565073623831) (13626066671597503352668160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-18402053086856286777669675099314407907760386123831) (13626066671597503352668160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-56103820405651689759716113830531652674935079533) (41542886193894827294720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-18402053086856286777669675099314407907760386123831) (13626066671597503352668160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (644245094400000000000) + (-607888463) * (1)) * (644245094400000000000) = (-607888463) * (1) * (644245094400000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (51539607552000000000000) + (-48631077019) * (1)) * (51539607552000000000000) = (-48631077019) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-607888463 : Int) * (1) + (0) * (644245094400000000000)) * (644245094400000000000) = (-607888463) * (644245094400000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-48631077019 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (-48631077019) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-607888463 : Int) * (8246337208320000000000) + (-21515633741023793569) * (644245094400000000000)) * (41231686041600000000000) = (-107578168744023829477) * (644245094400000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-607888463) (644245094400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-21515633741023793569) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-107578168744023829477) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-48631077019 : Int) * (824633720832000000000) + (-2151563372809947481) * (51539607552000000000000)) * (103079215104000000000000) = (-268945421698505589163) * (51539607552000000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-48631077019) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2151563372809947481) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-268945421698505589163) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-107578168744023829477) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (-268945421698505589163) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-107578168744023829477 : Int) * (103079215104000000000000) + (-237530471033351787829) * (41231686041600000000000)) * (206158430208000000000000) = (-1012951785786822723043) * (41231686041600000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-107578168744023829477) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-237530471033351787829) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1012951785786822723043) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-268945421698505589163 : Int) * (412316860416000000000000) + (-950121882684833209613) * (103079215104000000000000)) * (27487790694400000000000) = (-135060237965257037751) * (103079215104000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-268945421698505589163) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-950121882684833209613) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-135060237965257037751) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1012951785786822723043) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-135060237965257037751) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (128849018880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-1012951785786822723043 : Int) * (128849018880000000000) + (204794179209115447) * (206158430208000000000000)) * (68719476736000000000000) = (-228427033017412669281) * (206158430208000000000000) * (128849018880000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-1012951785786822723043) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (204794179209115447) (128849018880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-228427033017412669281) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-135060237965257037751 : Int) * (1030792151040000000000) + (1638353438890007413) * (27487790694400000000000)) * (82463372083200000000000) = (-274112438784570520213) * (27487790694400000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-135060237965257037751) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1638353438890007413) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-274112438784570520213) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-228427033017412669281) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-274112438784570520213) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-228427033017412669281 : Int) * (6871947673600000000000) + (57947702643259239393) * (68719476736000000000000)) * (68719476736000000000000) = (351049993415179724649) * (68719476736000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-228427033017412669281) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (57947702643259239393) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (351049993415179724649) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-274112438784570520213 : Int) * (25769803776000000000000) + (217303885052947875403) * (82463372083200000000000)) * (412316860416000000000000) = (2106299966924313405383) * (82463372083200000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-274112438784570520213) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (217303885052947875403) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2106299966924313405383) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (351049993415179724649) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2106299966924313405383) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((351049993415179724649 : Int) * (103079215104000000000000) + (1859995253136410050633) * (68719476736000000000000)) * (206158430208000000000000) = (4773140486518359275213) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (351049993415179724649) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1859995253136410050633) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4773140486518359275213) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((2106299966924313405383 : Int) * (10307921510400000000000) + (185999526654266005049) * (412316860416000000000000)) * (412316860416000000000000) = (9546281033094953607343) * (412316860416000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (2106299966924313405383) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (185999526654266005049) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9546281033094953607343) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4773140486518359275213) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9546281033094953607343) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((4773140486518359275213 : Int) * (5153960755200000000000) + (137059414779788032909) * (206158430208000000000000)) * (68719476736000000000000) = (3418505692569960197191) * (206158430208000000000000) * (5153960755200000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (4773140486518359275213) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (137059414779788032909) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((9546281033094953607343 : Int) * (20615843020800000000000) + (548237661837902131607) * (412316860416000000000000)) * (412316860416000000000000) = (20511034269852996239483) * (412316860416000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (9546281033094953607343) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (548237661837902131607) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (3418505692569960197191)) * (34359738368000000000000) = (3418505692569960197191) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (20511034269852996239483)) * (206158430208000000000000) = (20511034269852996239483) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (41542886193894827294720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (31904936596911227362344960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-56103820405651689759716113830531652674935079533 : Int) * (206158430208000000000000) - (20511034269852996239483) * (41542886193894827294720000000000000000000000000)) * (31904936596911227362344960000000000000000000000000) = (-46262007601157910522111519248261768980554975065719) * (41542886193894827294720000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-56103820405651689759716113830531652674935079533) (41542886193894827294720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20511034269852996239483) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-46262007601157910522111519248261768980554975065719) (31904936596911227362344960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (13626066671597503352668160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (218017066745560053642690560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-18402053086856286777669675099314407907760386123831 : Int) * (34359738368000000000000) - (3418505692569960197191) * (13626066671597503352668160000000000000000000000000)) * (218017066745560053642690560000000000000000000000000) = (-316123718387737250368983687617370961221430582278171) * (13626066671597503352668160000000000000000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-18402053086856286777669675099314407907760386123831) (13626066671597503352668160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3418505692569960197191) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-316123718387737250368983687617370961221430582278171) (218017066745560053642690560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-46262007601157910522111519248261768980554975065719) (31904936596911227362344960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-316123718387737250368983687617370961221430582278171) (218017066745560053642690560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (41231686041600000000000) + (15238756590603611508047) * (1)) * (41231686041600000000000) = (15238756590603611508047) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (76193782955644422074473) * (1)) * (206158430208000000000000) = (76193782955644422074473) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (858993459200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((15238756590603611508047 : Int) * (8246337208320000000000) + (1640448145738374395693) * (41231686041600000000000)) * (858993459200000000000) = (488354110818655905969) * (41231686041600000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (15238756590603611508047) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1640448145738374395693) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (488354110818655905969) (858993459200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((76193782955644422074473 : Int) * (329853488332800000000000) + (65617925830252262371111) * (206158430208000000000000)) * (1649267441664000000000000) = (937639892796416688451339) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (76193782955644422074473) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (65617925830252262371111) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (937639892796416688451339) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (488354110818655905969) (858993459200000000000)), (Li2Lean.P0.Q11Data.N3.frac (937639892796416688451339) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (858993459200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((488354110818655905969 : Int) * (13743895347200000000000) + (75899303712820571753) * (858993459200000000000)) * (13743895347200000000000) = (7889565076811315067257) * (858993459200000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (488354110818655905969) (858993459200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (75899303712820571753) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((937639892796416688451339 : Int) * (137438953472000000000000) + (758993037134893253297) * (1649267441664000000000000)) * (1649267441664000000000000) = (946747809242035407490903) * (1649267441664000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (937639892796416688451339) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (758993037134893253297) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((7889565076811315067257 : Int) * (1) + (0) * (13743895347200000000000)) * (13743895347200000000000) = (7889565076811315067257) * (13743895347200000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((946747809242035407490903 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (946747809242035407490903) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (31904936596911227362344960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (255239492775289818898759680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-46262007601157910522111519248261768980554975065719 : Int) * (1649267441664000000000000) - (946747809242035407490903) * (31904936596911227362344960000000000000000000000000)) * (255239492775289818898759680000000000000000000000000) = (-516614099371431190587873496812854773788881939197627) * (31904936596911227362344960000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-46262007601157910522111519248261768980554975065719) (31904936596911227362344960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (946747809242035407490903) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-516614099371431190587873496812854773788881939197627) (255239492775289818898759680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (218017066745560053642690560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (436034133491120107285381120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-316123718387737250368983687617370961221430582278171 : Int) * (13743895347200000000000) - (7889565076811315067257) * (218017066745560053642690560000000000000000000000000)) * (436034133491120107285381120000000000000000000000000) = (-882549085979320398376483692164069738262398518071967) * (218017066745560053642690560000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-316123718387737250368983687617370961221430582278171) (218017066745560053642690560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7889565076811315067257) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-882549085979320398376483692164069738262398518071967) (436034133491120107285381120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-516614099371431190587873496812854773788881939197627) (255239492775289818898759680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-882549085979320398376483692164069738262398518071967) (436034133491120107285381120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-287731646655) * (51539607552000000000000)) * (51539607552000000000000) = (17949434507378583314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-287731646655) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-287731646733) * (103079215104000000000000)) * (103079215104000000000000) = (35898869022154219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-287731646733) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G021082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (17949434507378583314171)) * (25769803776000000000000) = (17949434507378583314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (35898869022154219454039)) * (51539607552000000000000) = (35898869022154219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G021082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (255239492775289818898759680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (85079830925096606299586560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-516614099371431190587873496812854773788881939197627 : Int) * (51539607552000000000000) - (35898869022154219454039) * (255239492775289818898759680000000000000000000000000)) * (85079830925096606299586560000000000000000000000000) = (-231465331601177528665043948550085464000343458899209) * (255239492775289818898759680000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-516614099371431190587873496812854773788881939197627) (255239492775289818898759680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (35898869022154219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-231465331601177528665043948550085464000343458899209) (85079830925096606299586560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (436034133491120107285381120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (1308102400473360321856143360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-882549085979320398376483692164069738262398518071967 : Int) * (25769803776000000000000) - (17949434507378583314171) * (436034133491120107285381120000000000000000000000000)) * (1308102400473360321856143360000000000000000000000000) = (-3558779471839739747710368149974556926068631101090901) * (436034133491120107285381120000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-882549085979320398376483692164069738262398518071967) (436034133491120107285381120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17949434507378583314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3558779471839739747710368149974556926068631101090901) (1308102400473360321856143360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G021082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-231465331601177528665043948550085464000343458899209) (85079830925096606299586560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3558779471839739747710368149974556926068631101090901) (1308102400473360321856143360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G021082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-231465331601177528665043948550085464000343458899209) (85079830925096606299586560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3558779471839739747710368149974556926068631101090901) (1308102400473360321856143360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G021082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G021082FS48.v))) q11EdgeS005G021082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082E0.g q11EdgeS005G021082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G021082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F00.g q11EdgeS005G021082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P00.g q11EdgeS005G021082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P01.g q11EdgeS005G021082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P02.g q11EdgeS005G021082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P03.g q11EdgeS005G021082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P04.g q11EdgeS005G021082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P05.g q11EdgeS005G021082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P06.g q11EdgeS005G021082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082P07.g q11EdgeS005G021082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F01.g q11EdgeS005G021082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F02.g q11EdgeS005G021082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F03.g q11EdgeS005G021082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G021082F04.g q11EdgeS005G021082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G021082FS48.v))) = q11EdgeS005G021082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G021082DCore_exact : q11DIcore q11EdgeS005G021082Xp q11EdgeS005G021082Yp q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 = q11EdgeS005G021082D := by
  refine q11DICore082_exact q11EdgeS005G021082Xp q11EdgeS005G021082Yp q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 q11EdgeGlobals082L11 q11EdgeS005G021082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G021082Xp = N3.frac (-5238180753667800000) (5197931927336694089) := by simp only [q11EdgeS005G021082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G021082Yp = N3.frac (-732326411360102946381) (1039586385467338817800) := by simp only [q11EdgeS005G021082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G021082FS48.c0 = N3.frac (21158435532395474823275918983686562630328716640085967485745965340965344739315517667824357764610962329481586493662917761387123039108066061044933751194378622733414197986323668707641867538866620694572406817772215567927469399182454700307681074328586732426545922397380444010745991828753385339107427850141290442765533085297955422606336241101266251985783360338036304995789618367512214631115415810799519874625984619446026808445681290411885873892423594912051878625963373613789317291554302555765605347585722850469439510215531715574710307591632442828188288725690691581274408599917997145412466574716454649708444517320082894836949292527053404547070142121851132602546207077302336605134963431047601748405636838325157812078335835155665336164449849490813607420030527385351517811282593219204669266643850247389419789854081923080426995688685630627705662404015974054108613841297991883991928621498131802330349423609796481) (22901725585266898314016810833597911941848218882835014374371260628767445668533235908117300716370032868877663621158092956329162613758317852270102859291224954525079548892871597643934926685767170383658537720934919057172316520946090574511009528213075828871084373334146330602314404700817674481681926771309548213635527218793789487181788881773202635273135497720341195799710970816104590787835478077233532089784270002679203866024252456563920827143198444136693420566454162710031710452271075955025424420525876432604531316728755862747569921134183830174665787085148645414302897429505473923328429687356751844611008778595467218171854787136106426427310973688256203522981055841237711169717709516382418747961369726753848556793525892755157473559169913686020668562071245076814846744656611267978948712599273119797720571048095114208218809539752242016016616830457726145427649347280435310340820689225574234330349423609796481) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G021082FS48.c1 = N3.frac (-103576556759035968150044456429122335805358417486062598857437863860353161762085749307612719337837479655715088946315706110640780078667578843468180200836730245680402960091577301120053728008266201207262377816956275208519629042280795367695373628614977476010038862174227304060037051108325775190312440961944148539427983364450545423887901365213394523450418818632769017007148503965525028907957083695874312479771851491500490794159964482381085687677782319565938058888202686834023546878557523299108506103665650436241237409263751610419472155989170548077436928483110451786773745813403472874938483147972170471366484311565092780976153819541992962819266238763690517150187987540309942835281082395991246094379603293410096476194548310083175302472251535496956815137625766914398033514725009161589371701096702417697421551542580830193195573291747257663395811957008552328247510529740134209410763541424085264667527392134436480796124404645700809) (119041610610762447195149882796371596817371003872735200523077039075589237043891188499649549684985407665015867997270905497511436304137694016501052775326365646210388281162902866471923694493052687941413718984215123901459041185018620470124142223796425083333019195354016302649543475661218142976546788288174371781632703344837344019705656311787007935865724534893284841559187808266149610009594036444988806857562303316536790309231394505198098516476680786837950355668031900242442819216191333277107857591904017485799269962498101866921982550039448273512117152703668219601909261594785476347422582041814610133504841806259026430897562105414293381391476527144632858253583500817108039246203857667249132544296778921306469470821506951926771987284977063577947388385398667070094977175896526207822503625814615914355802623208046838621210035572297542835535008396851998967734055168335929234472735906246392119005459566377138242796124404645700809) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G021082FS48.s0 = N3.frac (8764110942037023072220742747950371581616063607452770371631600119445956997189960173233807569030798983758031576349892070512020921296257699635007843387659399245508195584909756975048173379132946311899453851505727887891415039867129281916089762243947470092995350872082457676854953948581709194942983345939710161053582057014322153290973223129648392556681657980065261975674611065114237346886810086877132656332011249390403720265131902214266038066981361448852143576262730346280894901047998096825879520985290390381380704786539416614007168388714588736055308717641427325979562398995469836031571799205738794242133295526982563482320265377181743124141846109045423363477298843765848704863086144654179705193737954673843168741589875458336702592886804738635218452335434264361064190772135793177076344831354751452822708047637977225457899449006379842625861174679991192887260353197934947363766865330308062791351328000000000) (22901725585266898314016810833597911941848218882835014374371260628767445668533235908117300716370032868877663621158092956329162613758317852270102859291224954525079548892871597643934926685767170383658537720934919057172316520946090574511009528213075828871084373334146330602314404700817674481681926771309548213635527218793789487181788881773202635273135497720341195799710970816104590787835478077233532089784270002679203866024252456563920827143198444136693420566454162710031710452271075955025424420525876432604531316728755862747569921134183830174665787085148645414302897429505473923328429687356751844611008778595467218171854787136106426427310973688256203522981055841237711169717709516382418747961369726753848556793525892755157473559169913686020668562071245076814846744656611267978948712599273119797720571048095114208218809539752242016016616830457726145427649347280435310340820689225574234330349423609796481) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G021082FS48.s1 = N3.frac (58675394730215415551937096833013371080769866073437294115588870965570681703270470346277559156604152640230510816046302546422757017204394181239367236978511233099801506629555572842331949106886303660014249445883938822775446495875702239531507843641757294746763870297051338336916053590664149984550711303927427862504025919559257518568272308548748787223335971685525807357061360339691308670103552359603345112718742824122361650702341223613246374243431757064498145006497011478663301484438107860738330726812798117639903949629867828693219872244371429918435474618706574621375741219588818163582547497322720243775360297685794202097930152807162780414162480921977381888284102098229642782798961067978300200870266685786895471955258317435339441447081481546038417187945323028879007532832393333341701577831909544648732230379486373921008202672341215167916399380860915140870661523967854903155502197303902081566980333162063405530518554000000000) (119041610610762447195149882796371596817371003872735200523077039075589237043891188499649549684985407665015867997270905497511436304137694016501052775326365646210388281162902866471923694493052687941413718984215123901459041185018620470124142223796425083333019195354016302649543475661218142976546788288174371781632703344837344019705656311787007935865724534893284841559187808266149610009594036444988806857562303316536790309231394505198098516476680786837950355668031900242442819216191333277107857591904017485799269962498101866921982550039448273512117152703668219601909261594785476347422582041814610133504841806259026430897562105414293381391476527144632858253583500817108039246203857667249132544296778921306469470821506951926771987284977063577947388385398667070094977175896526207822503625814615914355802623208046838621210035572297542835535008396851998967734055168335929234472735906246392119005459566377138242796124404645700809) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G021082FS48.v.lo = N3.frac (-287731646733) (1099511627776) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G021082FS48.v.hi = N3.frac (-287731646655) (1099511627776) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G021082FS48.d.lo = N3.frac (18267118487) (137438953472) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G021082FS48.d.hi = N3.frac (146136948757) (1099511627776) := by simp only [q11LiteralS005G021082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G021082P00.g.lo = N3.frac (-10147518165) (1099511627776) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G021082P00.g.hi = N3.frac (-5073759081) (549755813888) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G021082P00.l.lo = N3.frac (-26741477933) (274877906944) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G021082P00.l.hi = N3.frac (-213931823461) (2199023255552) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G021082P00.a.lo = N3.frac (55627736789) (549755813888) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G021082P00.a.hi = N3.frac (27813868395) (274877906944) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G021082PE.getD 0 dflt).g.lo = q11EdgeS005G021082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G021082PE.getD 0 dflt).g.lo = N3.frac (-10147518165) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G021082PE.getD 0 dflt).g.hi = q11EdgeS005G021082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G021082PE.getD 0 dflt).g.hi = N3.frac (-5073759081) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G021082PE.getD 0 dflt).l.lo = q11EdgeS005G021082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G021082PE.getD 0 dflt).l.lo = N3.frac (-26741477933) (274877906944) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G021082PE.getD 0 dflt).l.hi = q11EdgeS005G021082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G021082PE.getD 0 dflt).l.hi = N3.frac (-213931823461) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G021082PE.getD 0 dflt).a.lo = q11EdgeS005G021082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G021082PE.getD 0 dflt).a.lo = N3.frac (55627736789) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G021082PE.getD 0 dflt).a.hi = q11EdgeS005G021082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G021082PE.getD 0 dflt).a.hi = N3.frac (27813868395) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-5238180753667800000 : Int) * 1 < (0 : Int) * 5197931927336694089 := by decide +kernel
  have hBridge38 : q11EdgeS005G021082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-5238180753667800000 : Int) * (-213931823461 : Int) * (178599581077962795944092106752 : Int) = (17509586878913558091253996875 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) = N3.frac (17509586878913558091253996875) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-5238180753667800000 : Int) * (-26741477933 : Int) * (22324947634745349493011513344 : Int) = (2188698359894887226760271875 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge48 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) = N3.frac (2188698359894887226760271875) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1039586385467338817800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-732326411360102946381 : Int) * 1 < (0 : Int) * 1039586385467338817800 := by decide +kernel
  have hBridge52 : q11EdgeS005G021082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-732326411360102946381 : Int) * (27813868395 : Int) * (57151865944948094702109474160640 : Int) = (-4073766085550507260858575105699 : Int) * 1039586385467338817800 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi) = N3.frac (-4073766085550507260858575105699) (57151865944948094702109474160640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-732326411360102946381 : Int) * (55627736789 : Int) * (571518659449480947021094741606400 : Int) = (-40737660854772746197225648110609 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo) = N3.frac (-40737660854772746197225648110609) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((17509586878913558091253996875 : Int) * 57151865944948094702109474160640 + (-4073766085550507260858575105699 : Int) * 178599581077962795944092106752) * (57151865944948094702109474160640 : Int) = (1529301715701831328342703894301 : Int) * 178599581077962795944092106752 * 57151865944948094702109474160640 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) = N3.frac (1529301715701831328342703894301) (57151865944948094702109474160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((2188698359894887226760271875 : Int) * 571518659449480947021094741606400 + (-40737660854772746197225648110609 : Int) * 22324947634745349493011513344) * (571518659449480947021094741606400 : Int) = (15293017158536366807837311889391 : Int) * 22324947634745349493011513344 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) = N3.frac (15293017158536366807837311889391) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G021082P01.g.lo = N3.frac (468384409) (137438953472) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G021082P01.g.hi = N3.frac (3747075275) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G021082P01.l.lo = N3.frac (-111854352801) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G021082P01.l.hi = N3.frac (-223708705599) (2199023255552) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G021082P01.a.lo = N3.frac (-40605291751) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G021082P01.a.hi = N3.frac (-40605291749) (1099511627776) := by simp only [q11EdgeS005G021082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G021082PE.getD 1 dflt).g.lo = q11EdgeS005G021082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G021082PE.getD 1 dflt).g.lo = N3.frac (468384409) (137438953472) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G021082PE.getD 1 dflt).g.hi = q11EdgeS005G021082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G021082PE.getD 1 dflt).g.hi = N3.frac (3747075275) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G021082PE.getD 1 dflt).l.lo = q11EdgeS005G021082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G021082PE.getD 1 dflt).l.lo = N3.frac (-111854352801) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G021082PE.getD 1 dflt).l.hi = q11EdgeS005G021082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G021082PE.getD 1 dflt).l.hi = N3.frac (-223708705599) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G021082PE.getD 1 dflt).a.lo = q11EdgeS005G021082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G021082PE.getD 1 dflt).a.lo = N3.frac (-40605291751) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G021082PE.getD 1 dflt).a.hi = q11EdgeS005G021082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G021082PE.getD 1 dflt).a.hi = N3.frac (-40605291749) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-5238180753667800000 : Int) * (-223708705599 : Int) * (178599581077962795944092106752 : Int) = (18309791189009653275718940625 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) = N3.frac (18309791189009653275718940625) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-5238180753667800000 : Int) * (-111854352801 : Int) * (89299790538981397972046053376 : Int) = (9154895594627596499273559375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) = N3.frac (9154895594627596499273559375) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-732326411360102946381 : Int) * (-40605291749 : Int) * (1143037318898961894042189483212800 : Int) = (29736327588775168036475008710369 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi) = N3.frac (29736327588775168036475008710369) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-732326411360102946381 : Int) * (-40605291751 : Int) * (1143037318898961894042189483212800 : Int) = (29736327590239820859195214603131 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo) = N3.frac (29736327590239820859195214603131) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((18309791189009653275718940625 : Int) * 1143037318898961894042189483212800 + (29736327588775168036475008710369 : Int) * 178599581077962795944092106752) * (1143037318898961894042189483212800 : Int) = (146918991198436949001076228710369 : Int) * 178599581077962795944092106752 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) = N3.frac (146918991198436949001076228710369) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((9154895594627596499273559375 : Int) * 1143037318898961894042189483212800 + (29736327590239820859195214603131 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (146918991201473056049896774603131 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) = N3.frac (146918991201473056049896774603131) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G021082P02.g.lo = N3.frac (8473028585) (549755813888) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G021082P02.g.hi = N3.frac (16946057173) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G021082P02.l.lo = N3.frac (-191881686401) (2199023255552) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G021082P02.l.hi = N3.frac (-191881686399) (2199023255552) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G021082P02.a.lo = N3.frac (-190941359569) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G021082P02.a.hi = N3.frac (-190941359567) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G021082PE.getD 2 dflt).g.lo = q11EdgeS005G021082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G021082PE.getD 2 dflt).g.lo = N3.frac (8473028585) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G021082PE.getD 2 dflt).g.hi = q11EdgeS005G021082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G021082PE.getD 2 dflt).g.hi = N3.frac (16946057173) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G021082PE.getD 2 dflt).l.lo = q11EdgeS005G021082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G021082PE.getD 2 dflt).l.lo = N3.frac (-191881686401) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G021082PE.getD 2 dflt).l.hi = q11EdgeS005G021082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G021082PE.getD 2 dflt).l.hi = N3.frac (-191881686399) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G021082PE.getD 2 dflt).a.lo = q11EdgeS005G021082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G021082PE.getD 2 dflt).a.lo = N3.frac (-190941359569) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G021082PE.getD 2 dflt).a.hi = q11EdgeS005G021082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G021082PE.getD 2 dflt).a.hi = N3.frac (-190941359567) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-5238180753667800000 : Int) * (-191881686399 : Int) * (178599581077962795944092106752 : Int) = (15704858698071285447253940625 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) = N3.frac (15704858698071285447253940625) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-5238180753667800000 : Int) * (-191881686401 : Int) * (178599581077962795944092106752 : Int) = (15704858698234978595806059375 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) = N3.frac (15704858698234978595806059375) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-732326411360102946381 : Int) * (-190941359567 : Int) * (1143037318898961894042189483212800 : Int) = (139831400631920170203070642377027 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi) = N3.frac (139831400631920170203070642377027) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-732326411360102946381 : Int) * (-190941359569 : Int) * (1143037318898961894042189483212800 : Int) = (139831400633384823025790848269789 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo) = N3.frac (139831400633384823025790848269789) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((15704858698071285447253940625 : Int) * 1143037318898961894042189483212800 + (139831400631920170203070642377027 : Int) * 178599581077962795944092106752) * (1143037318898961894042189483212800 : Int) = (240342496299576397065495862377027 : Int) * 178599581077962795944092106752 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) = N3.frac (240342496299576397065495862377027) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((15704858698234978595806059375 : Int) * 1143037318898961894042189483212800 + (139831400633384823025790848269789 : Int) * 178599581077962795944092106752) * (1143037318898961894042189483212800 : Int) = (240342496302088686038949628269789 : Int) * 178599581077962795944092106752 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) = N3.frac (240342496302088686038949628269789) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G021082P03.g.lo = N3.frac (26934498713) (1099511627776) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G021082P03.g.hi = N3.frac (6733624679) (274877906944) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G021082P03.l.lo = N3.frac (-121876472201) (2199023255552) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G021082P03.l.hi = N3.frac (-121876472199) (2199023255552) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G021082P03.a.lo = N3.frac (-41804322305) (137438953472) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G021082P03.a.hi = N3.frac (-167217289219) (549755813888) := by simp only [q11EdgeS005G021082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G021082PE.getD 3 dflt).g.lo = q11EdgeS005G021082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G021082PE.getD 3 dflt).g.lo = N3.frac (26934498713) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G021082PE.getD 3 dflt).g.hi = q11EdgeS005G021082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G021082PE.getD 3 dflt).g.hi = N3.frac (6733624679) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G021082PE.getD 3 dflt).l.lo = q11EdgeS005G021082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G021082PE.getD 3 dflt).l.lo = N3.frac (-121876472201) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G021082PE.getD 3 dflt).l.hi = q11EdgeS005G021082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G021082PE.getD 3 dflt).l.hi = N3.frac (-121876472199) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G021082PE.getD 3 dflt).a.lo = q11EdgeS005G021082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G021082PE.getD 3 dflt).a.lo = N3.frac (-41804322305) (137438953472) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G021082PE.getD 3 dflt).a.hi = q11EdgeS005G021082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G021082PE.getD 3 dflt).a.hi = N3.frac (-167217289219) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-5238180753667800000 : Int) * (-121876472199 : Int) * (178599581077962795944092106752 : Int) = (9975171734339538968460815625 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) = N3.frac (9975171734339538968460815625) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-5238180753667800000 : Int) * (-121876472201 : Int) * (178599581077962795944092106752 : Int) = (9975171734503232117012934375 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) = N3.frac (9975171734503232117012934375) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-732326411360102946381 : Int) * (-167217289219 : Int) * (571518659449480947021094741606400 : Int) = (122457637331114701542605726366439 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi) = N3.frac (122457637331114701542605726366439) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (28575932972474047351054737080320 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-732326411360102946381 : Int) * (-41804322305 : Int) * (28575932972474047351054737080320 : Int) = (6122881866592351397698291465641 : Int) * 1039586385467338817800 * 137438953472 := by decide +kernel
  have hBridge206 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo) = N3.frac (6122881866592351397698291465641) (28575932972474047351054737080320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((9975171734339538968460815625 : Int) * 571518659449480947021094741606400 + (122457637331114701542605726366439 : Int) * 178599581077962795944092106752) * (571518659449480947021094741606400 : Int) = (154378186881001226241680336366439 : Int) * 178599581077962795944092106752 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) = N3.frac (154378186881001226241680336366439) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (28575932972474047351054737080320 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (28575932972474047351054737080320 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((9975171734503232117012934375 : Int) * 28575932972474047351054737080320 + (6122881866592351397698291465641 : Int) * 178599581077962795944092106752) * (28575932972474047351054737080320 : Int) = (7718909344112868536420360965641 : Int) * 178599581077962795944092106752 * 28575932972474047351054737080320 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) = N3.frac (7718909344112868536420360965641) (28575932972474047351054737080320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G021082P04.g.lo = N3.frac (31525809513) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G021082P04.g.hi = N3.frac (31525809517) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G021082P04.l.lo = N3.frac (-10243774059) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G021082P04.l.hi = N3.frac (-5121887029) (549755813888) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G021082P04.a.lo = N3.frac (-58389228903) (137438953472) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G021082P04.a.hi = N3.frac (-233556915611) (549755813888) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G021082PE.getD 4 dflt).g.lo = q11EdgeS005G021082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G021082PE.getD 4 dflt).g.lo = N3.frac (31525809513) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G021082PE.getD 4 dflt).g.hi = q11EdgeS005G021082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G021082PE.getD 4 dflt).g.hi = N3.frac (31525809517) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G021082PE.getD 4 dflt).l.lo = q11EdgeS005G021082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G021082PE.getD 4 dflt).l.lo = N3.frac (-10243774059) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G021082PE.getD 4 dflt).l.hi = q11EdgeS005G021082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G021082PE.getD 4 dflt).l.hi = N3.frac (-5121887029) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G021082PE.getD 4 dflt).a.lo = q11EdgeS005G021082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G021082PE.getD 4 dflt).a.lo = N3.frac (-58389228903) (137438953472) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G021082PE.getD 4 dflt).a.hi = q11EdgeS005G021082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G021082PE.getD 4 dflt).a.hi = N3.frac (-233556915611) (549755813888) := hBridge233.trans hBridge222
  have hInt235 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-5238180753667800000 : Int) * (-5121887029 : Int) * (44649895269490698986023026688 : Int) = (419208907152633578046346875 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge239 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) = N3.frac (419208907152633578046346875) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-5238180753667800000 : Int) * (-10243774059 : Int) * (89299790538981397972046053376 : Int) = (838417814387113730368753125 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) = N3.frac (838417814387113730368753125) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-732326411360102946381 : Int) * (-233556915611 : Int) * (571518659449480947021094741606400 : Int) = (171039897857738035580179674853791 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi) = N3.frac (171039897857738035580179674853791) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-732326411360102946381 : Int) * (-58389228903 : Int) * (142879664862370236755273685401600 : Int) = (42759974464617590497884944450043 : Int) * 1039586385467338817800 * 137438953472 := by decide +kernel
  have hBridge254 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo) = N3.frac (42759974464617590497884944450043) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((419208907152633578046346875 : Int) * 571518659449480947021094741606400 + (171039897857738035580179674853791 : Int) * 44649895269490698986023026688) * (571518659449480947021094741606400 : Int) = (176405771869291745379172914853791 : Int) * 44649895269490698986023026688 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) = N3.frac (176405771869291745379172914853791) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((838417814387113730368753125 : Int) * 142879664862370236755273685401600 + (42759974464617590497884944450043 : Int) * 89299790538981397972046053376) * (142879664862370236755273685401600 : Int) = (44101442967636972466474949450043 : Int) * 89299790538981397972046053376 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) = N3.frac (44101442967636972466474949450043) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G021082P05.g.lo = N3.frac (29013519525) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G021082P05.g.hi = N3.frac (29013519529) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G021082P05.l.lo = N3.frac (52023287381) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G021082P05.l.hi = N3.frac (26011643691) (549755813888) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G021082P05.a.lo = N3.frac (-586784520053) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G021082P05.a.hi = N3.frac (-586784520051) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G021082PE.getD 5 dflt).g.lo = q11EdgeS005G021082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G021082PE.getD 5 dflt).g.lo = N3.frac (29013519525) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G021082PE.getD 5 dflt).g.hi = q11EdgeS005G021082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G021082PE.getD 5 dflt).g.hi = N3.frac (29013519529) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G021082PE.getD 5 dflt).l.lo = q11EdgeS005G021082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G021082PE.getD 5 dflt).l.lo = N3.frac (52023287381) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G021082PE.getD 5 dflt).l.hi = q11EdgeS005G021082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G021082PE.getD 5 dflt).l.hi = N3.frac (26011643691) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G021082PE.getD 5 dflt).a.lo = q11EdgeS005G021082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G021082PE.getD 5 dflt).a.lo = N3.frac (-586784520053) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G021082PE.getD 5 dflt).a.hi = q11EdgeS005G021082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G021082PE.getD 5 dflt).a.hi = N3.frac (-586784520051) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-5238180753667800000 : Int) * (26011643691 : Int) * (44649895269490698986023026688 : Int) = (-2128963927397822734060153125 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) = N3.frac (-2128963927397822734060153125) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-5238180753667800000 : Int) * (52023287381 : Int) * (89299790538981397972046053376 : Int) = (-4257927854713798893844246875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) = N3.frac (-4257927854713798893844246875) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-732326411360102946381 : Int) * (-586784520051 : Int) * (1143037318898961894042189483212800 : Int) = (429717801810609201522126072385431 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi) = N3.frac (429717801810609201522126072385431) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-732326411360102946381 : Int) * (-586784520053 : Int) * (1143037318898961894042189483212800 : Int) = (429717801812073854344846278278193 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo) = N3.frac (429717801812073854344846278278193) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-2128963927397822734060153125 : Int) * 1143037318898961894042189483212800 + (429717801810609201522126072385431 : Int) * 44649895269490698986023026688) * (1143037318898961894042189483212800 : Int) = (375216325269224939530186152385431 : Int) * 44649895269490698986023026688 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) = N3.frac (375216325269224939530186152385431) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-4257927854713798893844246875 : Int) * 1143037318898961894042189483212800 + (429717801812073854344846278278193 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (375216325271737228503639918278193 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) = N3.frac (375216325271737228503639918278193) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G021082P06.g.lo = N3.frac (18204357477) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G021082P06.g.hi = N3.frac (2275544685) (137438953472) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G021082P06.l.lo = N3.frac (243777248003) (2199023255552) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G021082P06.l.hi = N3.frac (121888624003) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G021082P06.a.lo = N3.frac (-692859539085) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G021082P06.a.hi = N3.frac (-692859539083) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G021082PE.getD 6 dflt).g.lo = q11EdgeS005G021082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G021082PE.getD 6 dflt).g.lo = N3.frac (18204357477) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G021082PE.getD 6 dflt).g.hi = q11EdgeS005G021082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G021082PE.getD 6 dflt).g.hi = N3.frac (2275544685) (137438953472) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G021082PE.getD 6 dflt).l.lo = q11EdgeS005G021082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G021082PE.getD 6 dflt).l.lo = N3.frac (243777248003) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G021082PE.getD 6 dflt).l.hi = q11EdgeS005G021082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G021082PE.getD 6 dflt).l.hi = N3.frac (121888624003) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G021082PE.getD 6 dflt).a.lo = q11EdgeS005G021082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G021082PE.getD 6 dflt).a.lo = N3.frac (-692859539085) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G021082PE.getD 6 dflt).a.hi = q11EdgeS005G021082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G021082PE.getD 6 dflt).a.hi = N3.frac (-692859539083) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-5238180753667800000 : Int) * (121888624003 : Int) * (89299790538981397972046053376 : Int) = (-9976166317868213083878178125 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) = N3.frac (-9976166317868213083878178125) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-5238180753667800000 : Int) * (243777248003 : Int) * (178599581077962795944092106752 : Int) = (-19952332635490886444928178125 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) = N3.frac (-19952332635490886444928178125) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-732326411360102946381 : Int) * (-692859539083 : Int) * (1143037318898961894042189483212800 : Int) = (507399339833268382564969922908623 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi) = N3.frac (507399339833268382564969922908623) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-732326411360102946381 : Int) * (-692859539085 : Int) * (228607463779792378808437896642560 : Int) = (101479867966946607077538025760277 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo) = N3.frac (101479867966946607077538025760277) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-9976166317868213083878178125 : Int) * 1143037318898961894042189483212800 + (507399339833268382564969922908623 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (379704410964555255091329242908623 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) = N3.frac (379704410964555255091329242908623) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-19952332635490886444928178125 : Int) * 228607463779792378808437896642560 + (101479867966946607077538025760277 : Int) * 178599581077962795944092106752) * (228607463779792378808437896642560 : Int) = (75940882193518272428029957760277 : Int) * 178599581077962795944092106752 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) = N3.frac (75940882193518272428029957760277) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G021082P07.g.lo = N3.frac (-817796015) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G021082P07.g.hi = N3.frac (-817795945) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G021082P07.l.lo = N3.frac (98014293001) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G021082P07.l.hi = N3.frac (196028586177) (1099511627776) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G021082P07.a.lo = N3.frac (-392939837635) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G021082P07.a.hi = N3.frac (-196469918817) (274877906944) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G021082PE.getD 7 dflt).g.lo = q11EdgeS005G021082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G021082PE.getD 7 dflt).g.lo = N3.frac (-817796015) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G021082PE.getD 7 dflt).g.hi = q11EdgeS005G021082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G021082PE.getD 7 dflt).g.hi = N3.frac (-817795945) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G021082PE.getD 7 dflt).l.lo = q11EdgeS005G021082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G021082PE.getD 7 dflt).l.lo = N3.frac (98014293001) (549755813888) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G021082PE.getD 7 dflt).l.hi = q11EdgeS005G021082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G021082PE.getD 7 dflt).l.hi = N3.frac (196028586177) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G021082PE.getD 7 dflt).a.lo = q11EdgeS005G021082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G021082PE.getD 7 dflt).a.lo = N3.frac (-392939837635) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G021082PE.getD 7 dflt).a.hi = q11EdgeS005G021082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G021082PE.getD 7 dflt).a.hi = N3.frac (-196469918817) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-5238180753667800000 : Int) * (196028586177 : Int) * (89299790538981397972046053376 : Int) = (-16044268238766736580156259375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) = N3.frac (-16044268238766736580156259375) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-5238180753667800000 : Int) * (98014293001 : Int) * (44649895269490698986023026688 : Int) = (-8022134112221793040922934375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge388 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) = N3.frac (-8022134112221793040922934375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-732326411360102946381 : Int) * (-196469918817 : Int) * (285759329724740473510547370803200 : Int) = (143880110587464372428237573951277 : Int) * 1039586385467338817800 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi) = N3.frac (143880110587464372428237573951277) (285759329724740473510547370803200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-732326411360102946381 : Int) * (-392939837635 : Int) * (114303731889896189404218948321280 : Int) = (57552044235132214253567050169787 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo) = N3.frac (57552044235132214253567050169787) (114303731889896189404218948321280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-16044268238766736580156259375 : Int) * 285759329724740473510547370803200 + (143880110587464372428237573951277 : Int) * 89299790538981397972046053376) * (285759329724740473510547370803200 : Int) = (92538452223410815371737543951277 : Int) * 89299790538981397972046053376 * 285759329724740473510547370803200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) = N3.frac (92538452223410815371737543951277) (285759329724740473510547370803200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-8022134112221793040922934375 : Int) * 114303731889896189404218948321280 + (57552044235132214253567050169787 : Int) * 44649895269490698986023026688) * (114303731889896189404218948321280 : Int) = (37015380907844424068804338169787 : Int) * 44649895269490698986023026688 * 114303731889896189404218948321280 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) = N3.frac (37015380907844424068804338169787) (114303731889896189404218948321280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G021082P08.g.lo = N3.frac (-30874933855) (1099511627776) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G021082P08.g.hi = N3.frac (-15437466925) (549755813888) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G021082P08.l.lo = N3.frac (135962588535) (549755813888) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G021082P08.l.hi = N3.frac (543850354143) (2199023255552) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G021082P08.a.lo = N3.frac (-867011312367) (1099511627776) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G021082P08.a.hi = N3.frac (-216752828091) (274877906944) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G021082PE.getD 8 dflt).g.lo = q11EdgeS005G021082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G021082PE.getD 8 dflt).g.lo = N3.frac (-30874933855) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G021082PE.getD 8 dflt).g.hi = q11EdgeS005G021082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G021082PE.getD 8 dflt).g.hi = N3.frac (-15437466925) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G021082PE.getD 8 dflt).l.lo = q11EdgeS005G021082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G021082PE.getD 8 dflt).l.lo = N3.frac (135962588535) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G021082PE.getD 8 dflt).l.hi = q11EdgeS005G021082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G021082PE.getD 8 dflt).l.hi = N3.frac (543850354143) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G021082PE.getD 8 dflt).a.lo = q11EdgeS005G021082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G021082PE.getD 8 dflt).a.lo = N3.frac (-867011312367) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G021082PE.getD 8 dflt).a.hi = q11EdgeS005G021082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G021082PE.getD 8 dflt).a.hi = N3.frac (-216752828091) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-5238180753667800000 : Int) * (543850354143 : Int) * (178599581077962795944092106752 : Int) = (-44512288405426244940245240625 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) = N3.frac (-44512288405426244940245240625) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-5238180753667800000 : Int) * (135962588535 : Int) * (44649895269490698986023026688 : Int) = (-11128072101295176304354265625 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) = N3.frac (-11128072101295176304354265625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-732326411360102946381 : Int) * (-216752828091 : Int) * (285759329724740473510547370803200 : Int) = (158733820748035343432983483588671 : Int) * 1039586385467338817800 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi) = N3.frac (158733820748035343432983483588671) (285759329724740473510547370803200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-732326411360102946381 : Int) * (-867011312367 : Int) * (1143037318898961894042189483212800 : Int) = (634935282994338352966014243193827 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo) = N3.frac (634935282994338352966014243193827) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-44512288405426244940245240625 : Int) * 285759329724740473510547370803200 + (158733820748035343432983483588671 : Int) * 178599581077962795944092106752) * (285759329724740473510547370803200 : Int) = (87514159299353351528591098588671 : Int) * 178599581077962795944092106752 * 285759329724740473510547370803200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi)) = N3.frac (87514159299353351528591098588671) (285759329724740473510547370803200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-11128072101295176304354265625 : Int) * 1143037318898961894042189483212800 + (634935282994338352966014243193827 : Int) * 44649895269490698986023026688) * (1143037318898961894042189483212800 : Int) = (350056637201181839574545043193827 : Int) * 44649895269490698986023026688 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo)) = N3.frac (350056637201181839574545043193827) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G021082F00.g.lo = N3.frac (1761450413) (137438953472) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G021082F00.g.hi = N3.frac (14091603317) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G021082F00.l.lo = N3.frac (57832799595) (274877906944) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G021082F00.l.hi = N3.frac (462662396785) (2199023255552) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G021082F00.a.lo = N3.frac (825114602545) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G021082F00.a.hi = N3.frac (825114602547) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G021082FE.getD 0 dflt).g.lo = q11EdgeS005G021082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G021082FE.getD 0 dflt).g.lo = N3.frac (1761450413) (137438953472) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G021082FE.getD 0 dflt).g.hi = q11EdgeS005G021082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G021082FE.getD 0 dflt).g.hi = N3.frac (14091603317) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G021082FE.getD 0 dflt).l.lo = q11EdgeS005G021082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G021082FE.getD 0 dflt).l.lo = N3.frac (57832799595) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G021082FE.getD 0 dflt).l.hi = q11EdgeS005G021082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G021082FE.getD 0 dflt).l.hi = N3.frac (462662396785) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G021082FE.getD 0 dflt).a.lo = q11EdgeS005G021082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G021082FE.getD 0 dflt).a.lo = N3.frac (825114602545) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G021082FE.getD 0 dflt).a.hi = q11EdgeS005G021082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G021082FE.getD 0 dflt).a.hi = N3.frac (825114602547) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-5238180753667800000 : Int) * (462662396785 : Int) * (178599581077962795944092106752 : Int) = (-37867332223203156682469109375 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) = N3.frac (-37867332223203156682469109375) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-5238180753667800000 : Int) * (57832799595 : Int) * (22324947634745349493011513344 : Int) = (-4733416527644624040695953125 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) = N3.frac (-4733416527644624040695953125) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-732326411360102946381 : Int) * (825114602547 : Int) * (1143037318898961894042189483212800 : Int) = (-604253215844062168296162467032407 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi) = N3.frac (-604253215844062168296162467032407) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-732326411360102946381 : Int) * (825114602545 : Int) * (228607463779792378808437896642560 : Int) = (-120850643168519503094688452227929 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo) = N3.frac (-120850643168519503094688452227929) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-37867332223203156682469109375 : Int) * 1143037318898961894042189483212800 + (-604253215844062168296162467032407 : Int) * 178599581077962795944092106752) * (1143037318898961894042189483212800 : Int) = (-846604142072562371063964767032407 : Int) * 178599581077962795944092106752 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) = N3.frac (-846604142072562371063964767032407) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-4733416527644624040695953125 : Int) * 228607463779792378808437896642560 + (-120850643168519503094688452227929 : Int) * 22324947634745349493011513344) * (228607463779792378808437896642560 : Int) = (-169320828411600453271415012227929 : Int) * 22324947634745349493011513344 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) = N3.frac (-169320828411600453271415012227929) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G021082F01.g.lo = N3.frac (268145903201) (549755813888) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G021082F01.g.hi = N3.frac (536291806407) (1099511627776) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G021082F01.l.lo = N3.frac (98723902471) (137438953472) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G021082F01.l.hi = N3.frac (789791219769) (1099511627776) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G021082F01.a.lo = N3.frac (153254315477) (137438953472) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G021082F01.a.hi = N3.frac (613017261909) (549755813888) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G021082FE.getD 1 dflt).g.lo = q11EdgeS005G021082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G021082FE.getD 1 dflt).g.lo = N3.frac (268145903201) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G021082FE.getD 1 dflt).g.hi = q11EdgeS005G021082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G021082FE.getD 1 dflt).g.hi = N3.frac (536291806407) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G021082FE.getD 1 dflt).l.lo = q11EdgeS005G021082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G021082FE.getD 1 dflt).l.lo = N3.frac (98723902471) (137438953472) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G021082FE.getD 1 dflt).l.hi = q11EdgeS005G021082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G021082FE.getD 1 dflt).l.hi = N3.frac (789791219769) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G021082FE.getD 1 dflt).a.lo = q11EdgeS005G021082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G021082FE.getD 1 dflt).a.lo = N3.frac (153254315477) (137438953472) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G021082FE.getD 1 dflt).a.hi = q11EdgeS005G021082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G021082FE.getD 1 dflt).a.hi = N3.frac (613017261909) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-5238180753667800000 : Int) * (789791219769 : Int) * (89299790538981397972046053376 : Int) = (-64641705731402991915917784375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) = N3.frac (-64641705731402991915917784375) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-5238180753667800000 : Int) * (98723902471 : Int) * (11162473817372674746505756672 : Int) = (-8080213216415143167705215625 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge532 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) = N3.frac (-8080213216415143167705215625) (11162473817372674746505756672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-732326411360102946381 : Int) * (613017261909 : Int) * (571518659449480947021094741606400 : Int) = (-448928731515614300794844060701329 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi) = N3.frac (-448928731515614300794844060701329) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-732326411360102946381 : Int) * (153254315477 : Int) * (142879664862370236755273685401600 : Int) = (-112232182878720493595870989438737 : Int) * 1039586385467338817800 * 137438953472 := by decide +kernel
  have hBridge542 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo) = N3.frac (-112232182878720493595870989438737) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-64641705731402991915917784375 : Int) * 571518659449480947021094741606400 + (-448928731515614300794844060701329 : Int) * 89299790538981397972046053376) * (571518659449480947021094741606400 : Int) = (-862635648196593449056717880701329 : Int) * 89299790538981397972046053376 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) = N3.frac (-862635648196593449056717880701329) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-8080213216415143167705215625 : Int) * 142879664862370236755273685401600 + (-112232182878720493595870989438737 : Int) * 11162473817372674746505756672) * (142879664862370236755273685401600 : Int) = (-215658912048834326142497749438737 : Int) * 11162473817372674746505756672 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) = N3.frac (-215658912048834326142497749438737) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G021082F02.g.lo = N3.frac (1542580284527) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G021082F02.g.hi = N3.frac (1542580284533) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G021082F02.l.lo = N3.frac (75072596817) (68719476736) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G021082F02.l.hi = N3.frac (1201161549073) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G021082F02.a.lo = N3.frac (1388929918595) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G021082F02.a.hi = N3.frac (1388929918597) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G021082FE.getD 2 dflt).g.lo = q11EdgeS005G021082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G021082FE.getD 2 dflt).g.lo = N3.frac (1542580284527) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G021082FE.getD 2 dflt).g.hi = q11EdgeS005G021082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G021082FE.getD 2 dflt).g.hi = N3.frac (1542580284533) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G021082FE.getD 2 dflt).l.lo = q11EdgeS005G021082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G021082FE.getD 2 dflt).l.lo = N3.frac (75072596817) (68719476736) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G021082FE.getD 2 dflt).l.hi = q11EdgeS005G021082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G021082FE.getD 2 dflt).l.hi = N3.frac (1201161549073) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G021082FE.getD 2 dflt).a.lo = q11EdgeS005G021082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G021082FE.getD 2 dflt).a.lo = N3.frac (1388929918595) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G021082FE.getD 2 dflt).a.hi = q11EdgeS005G021082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G021082FE.getD 2 dflt).a.hi = N3.frac (1388929918597) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-5238180753667800000 : Int) * (1201161549073 : Int) * (89299790538981397972046053376 : Int) = (-98310957943749832413124209375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge575 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) = N3.frac (-98310957943749832413124209375) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-5238180753667800000 : Int) * (75072596817 : Int) * (5581236908686337373252878336 : Int) = (-6144434871479249114928009375 : Int) * 5197931927336694089 * 68719476736 := by decide +kernel
  have hBridge580 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) = N3.frac (-6144434871479249114928009375) (5581236908686337373252878336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-732326411360102946381 : Int) * (1388929918597 : Int) * (1143037318898961894042189483212800 : Int) = (-1017150062916820921370502185747457 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi) = N3.frac (-1017150062916820921370502185747457) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-732326411360102946381 : Int) * (1388929918595 : Int) * (228607463779792378808437896642560 : Int) = (-203430012583071253709556395970939 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo) = N3.frac (-203430012583071253709556395970939) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-98310957943749832413124209375 : Int) * 1143037318898961894042189483212800 + (-1017150062916820921370502185747457 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (-2275530324596818776258492065747457 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) = N3.frac (-2275530324596818776258492065747457) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-6144434871479249114928009375 : Int) * 228607463779792378808437896642560 + (-203430012583071253709556395970939 : Int) * 5581236908686337373252878336) * (228607463779792378808437896642560 : Int) = (-455106064918861297457007659970939 : Int) * 5581236908686337373252878336 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) = N3.frac (-455106064918861297457007659970939) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G021082F03.g.lo = N3.frac (2904504431613) (1099511627776) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G021082F03.g.hi = N3.frac (2904504431619) (1099511627776) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G021082F03.l.lo = N3.frac (3018755873335) (2199023255552) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G021082F03.l.hi = N3.frac (3018755873337) (2199023255552) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G021082F03.a.lo = N3.frac (736681956587) (549755813888) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G021082F03.a.hi = N3.frac (184170489147) (137438953472) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G021082FE.getD 3 dflt).g.lo = q11EdgeS005G021082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G021082FE.getD 3 dflt).g.lo = N3.frac (2904504431613) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G021082FE.getD 3 dflt).g.hi = q11EdgeS005G021082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G021082FE.getD 3 dflt).g.hi = N3.frac (2904504431619) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G021082FE.getD 3 dflt).l.lo = q11EdgeS005G021082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G021082FE.getD 3 dflt).l.lo = N3.frac (3018755873335) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G021082FE.getD 3 dflt).l.hi = q11EdgeS005G021082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G021082FE.getD 3 dflt).l.hi = N3.frac (3018755873337) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G021082FE.getD 3 dflt).a.lo = q11EdgeS005G021082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G021082FE.getD 3 dflt).a.lo = N3.frac (736681956587) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G021082FE.getD 3 dflt).a.hi = q11EdgeS005G021082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G021082FE.getD 3 dflt).a.hi = N3.frac (184170489147) (137438953472) := hBridge617.trans hBridge606
  have hInt619 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-5238180753667800000 : Int) * (3018755873337 : Int) * (178599581077962795944092106752 : Int) = (-247074826808367257108991384375 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) = N3.frac (-247074826808367257108991384375) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-5238180753667800000 : Int) * (3018755873335 : Int) * (178599581077962795944092106752 : Int) = (-247074826808203563960439265625 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) = N3.frac (-247074826808203563960439265625) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-732326411360102946381 : Int) * (184170489147 : Int) * (142879664862370236755273685401600 : Int) = (-134872913395457297195264683427007 : Int) * 1039586385467338817800 * 137438953472 := by decide +kernel
  have hBridge633 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi) = N3.frac (-134872913395457297195264683427007) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-732326411360102946381 : Int) * (736681956587 : Int) * (571518659449480947021094741606400 : Int) = (-539491653581096862369698630761647 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo) = N3.frac (-539491653581096862369698630761647) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-247074826808367257108991384375 : Int) * 142879664862370236755273685401600 + (-134872913395457297195264683427007 : Int) * 178599581077962795944092106752) * (142879664862370236755273685401600 : Int) = (-332532774842151102882457790927007 : Int) * 178599581077962795944092106752 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) = N3.frac (-332532774842151102882457790927007) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-247074826808203563960439265625 : Int) * 571518659449480947021094741606400 + (-539491653581096862369698630761647 : Int) * 178599581077962795944092106752) * (571518659449480947021094741606400 : Int) = (-1330131099367348267043104280761647 : Int) * 178599581077962795944092106752 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) = N3.frac (-1330131099367348267043104280761647) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G021082F04.g.lo = N3.frac (567498550297) (137438953472) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G021082F04.g.hi = N3.frac (2269994201227) (549755813888) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G021082F04.l.lo = N3.frac (1752994703365) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G021082F04.l.hi = N3.frac (3505989406761) (2199023255552) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G021082F04.a.lo = N3.frac (1524447207131) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G021082F04.a.hi = N3.frac (1524447207133) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G021082FE.getD 4 dflt).g.lo = q11EdgeS005G021082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G021082FE.getD 4 dflt).g.lo = N3.frac (567498550297) (137438953472) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G021082FE.getD 4 dflt).g.hi = q11EdgeS005G021082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G021082FE.getD 4 dflt).g.hi = N3.frac (2269994201227) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G021082FE.getD 4 dflt).l.lo = q11EdgeS005G021082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G021082FE.getD 4 dflt).l.lo = N3.frac (1752994703365) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G021082FE.getD 4 dflt).l.hi = q11EdgeS005G021082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G021082FE.getD 4 dflt).l.hi = N3.frac (3505989406761) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G021082FE.getD 4 dflt).a.lo = q11EdgeS005G021082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G021082FE.getD 4 dflt).a.lo = N3.frac (1524447207131) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G021082FE.getD 4 dflt).a.hi = q11EdgeS005G021082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G021082FE.getD 4 dflt).a.hi = N3.frac (1524447207133) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-5238180753667800000 : Int) * (3505989406761 : Int) * (178599581077962795944092106752 : Int) = (-286953222391541531201062434375 : Int) * 5197931927336694089 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) = N3.frac (-286953222391541531201062434375) (178599581077962795944092106752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-5238180753667800000 : Int) * (1752994703365 : Int) * (89299790538981397972046053376 : Int) = (-143476611194502143699252296875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) = N3.frac (-143476611194502143699252296875) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-732326411360102946381 : Int) * (1524447207133 : Int) * (1143037318898961894042189483212800 : Int) = (-1116392952507641420553879899735673 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi) = N3.frac (-1116392952507641420553879899735673) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-732326411360102946381 : Int) * (1524447207131 : Int) * (1143037318898961894042189483212800 : Int) = (-1116392952506176767731159693842911 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo) = N3.frac (-1116392952506176767731159693842911) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (178599581077962795944092106752 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-286953222391541531201062434375 : Int) * 1143037318898961894042189483212800 + (-1116392952507641420553879899735673 : Int) * 178599581077962795944092106752) * (1143037318898961894042189483212800 : Int) = (-2952893575813507220240679479735673 : Int) * 178599581077962795944092106752 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) = N3.frac (-2952893575813507220240679479735673) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-143476611194502143699252296875 : Int) * 1143037318898961894042189483212800 + (-1116392952506176767731159693842911 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (-2952893575795804207081589093842911 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) = N3.frac (-2952893575795804207081589093842911) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G021082E0.g.lo = N3.frac (-14931672841) (549755813888) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G021082E0.g.hi = N3.frac (-29863345679) (1099511627776) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G021082E0.l.lo = N3.frac (-4875283119) (137438953472) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G021082E0.l.hi = N3.frac (-39002264951) (1099511627776) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G021082E0.a.lo = N3.frac (99458998225) (274877906944) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G021082E0.a.hi = N3.frac (198917996451) (549755813888) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-5238180753667800000 : Int) * (-39002264951 : Int) * (89299790538981397972046053376 : Int) = (3192201775246568759957465625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) = N3.frac (3192201775246568759957465625) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-5238180753667800000 : Int) * (-4875283119 : Int) * (11162473817372674746505756672 : Int) = (399025221916051916779190625 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge712 : (q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) = N3.frac (399025221916051916779190625) (11162473817372674746505756672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-732326411360102946381 : Int) * (198917996451 : Int) * (571518659449480947021094741606400 : Int) = (-145672902495902523971210401293831 : Int) * 1039586385467338817800 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi) = N3.frac (-145672902495902523971210401293831) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (278789589975356559522485239808 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-732326411360102946381 : Int) * (99458998225 : Int) * (278789589975356559522485239808 : Int) = (-71059952436668389053585511389 : Int) * 1039586385467338817800 * 274877906944 := by decide +kernel
  have hBridge722 : (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo) = N3.frac (-71059952436668389053585511389) (278789589975356559522485239808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((3192201775246568759957465625 : Int) * 571518659449480947021094741606400 + (-145672902495902523971210401293831 : Int) * 89299790538981397972046053376) * (571518659449480947021094741606400 : Int) = (-125242811134324483907482621293831 : Int) * 89299790538981397972046053376 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) = N3.frac (-125242811134324483907482621293831) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (278789589975356559522485239808 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (11430373188989618940421894832128 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((399025221916051916779190625 : Int) * 278789589975356559522485239808 + (-71059952436668389053585511389 : Int) * 11162473817372674746505756672) * (11430373188989618940421894832128 : Int) = (-2504856222661366788415114766949 : Int) * 11162473817372674746505756672 * 278789589975356559522485239808 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) = N3.frac (-2504856222661366788415114766949) (11430373188989618940421894832128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G021082E2.g.lo = N3.frac (-199888690599) (549755813888) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G021082E2.g.hi = N3.frac (-199888690597) (549755813888) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G021082E2.l.lo = N3.frac (698816808379) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G021082E2.l.hi = N3.frac (174704202095) (274877906944) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G021082E2.a.lo = N3.frac (-1179041710759) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G021082E2.a.hi = N3.frac (-1179041710757) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-5238180753667800000 : Int) * (174704202095 : Int) * (22324947634745349493011513344 : Int) = (-14298940453108105370219390625 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge743 : (q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) = N3.frac (-14298940453108105370219390625) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-5238180753667800000 : Int) * (698816808379 : Int) * (89299790538981397972046053376 : Int) = (-57195761812350574906601503125 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) = N3.frac (-57195761812350574906601503125) (89299790538981397972046053376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-732326411360102946381 : Int) * (-1179041710757 : Int) * (1143037318898961894042189483212800 : Int) = (863443384882550297076690481920417 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi) = N3.frac (863443384882550297076690481920417) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-732326411360102946381 : Int) * (-1179041710759 : Int) * (1143037318898961894042189483212800 : Int) = (863443384884014949899410687813179 : Int) * 1039586385467338817800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo) = N3.frac (863443384884014949899410687813179) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-14298940453108105370219390625 : Int) * 1143037318898961894042189483212800 + (863443384882550297076690481920417 : Int) * 22324947634745349493011513344) * (1143037318898961894042189483212800 : Int) = (131337633683415302121457681920417 : Int) * 22324947634745349493011513344 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)) = N3.frac (131337633683415302121457681920417) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (89299790538981397972046053376 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-57195761812350574906601503125 : Int) * 1143037318898961894042189483212800 + (863443384884014949899410687813179 : Int) * 89299790538981397972046053376) * (1143037318898961894042189483212800 : Int) = (131337633685927591094911447813179 : Int) * 89299790538981397972046053376 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)) = N3.frac (131337633685927591094911447813179) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
  have hBridge769 : (3000000000000 : Rat) = N3.frac (3000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3000000000000 : Int)
  have hBridge770 : (denominator : Rat) = (3000000000000 : Rat) := by simp only [denominator, Nat.cast_ofNat]
  have hBridge771 : (denominator : Rat) = N3.frac (3000000000000) (1) := hBridge770.trans hBridge769
  have hInt772 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt773 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt774 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt775 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt776 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge777 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge4).trans (N3.div hInt772 hInt775 hInt773 hInt774 hInt776)
  have hBridge778 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (28 : Int)
  have hBridge779 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = (28 : Rat) := by rfl
  have hBridge780 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (28) (1) := hBridge779.trans hBridge778
  have hInt781 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt782 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt783 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt784 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt785 : (28 : Int) * 1 * (750000000000 : Int) = (7 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge786 : (((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (7) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge780 hBridge771).trans (N3.div hInt781 hInt784 hInt782 hInt783 hInt785)
  have hInt787 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt788 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt789 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt790 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt791 : (7 : Int) * 8 * (93750000000 : Int) = (7 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge792 : ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (7) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge786 hBridge777).trans (N3.div hInt787 hInt790 hInt788 hInt789 hInt791)
  have hBridge793 : (q11RhoPQ 0) = ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge794 : (q11RhoPQ 0) = N3.frac (7) (93750000000) := hBridge793.trans hBridge792
  have hInt795 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((1529301715701831328342703894301 : Int) * 1143037318898961894042189483212800 - (146918991201473056049896774603131 : Int) * 57151865944948094702109474160640) * (1143037318898961894042189483212800 : Int) = (-116332956887436429483042696717111 : Int) * 57151865944948094702109474160640 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))) = N3.frac (-116332956887436429483042696717111) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((15293017158536366807837311889391 : Int) * 1143037318898961894042189483212800 - (146918991198436949001076228710369 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-116332956881364215385401604931587 : Int) * 571518659449480947021094741606400 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))) = N3.frac (-116332956881364215385401604931587) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-116332956887436429483042696717111 : Int) * (35719916215592559188818421350400000000000000 : Int) = (-271443566070685002127099625673259 : Int) * 93750000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)))) = N3.frac (-271443566070685002127099625673259) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-116332956881364215385401604931587 : Int) * (35719916215592559188818421350400000000000000 : Int) = (-271443566056516502565937078173703 : Int) * 93750000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)))) = N3.frac (-271443566056516502565937078173703) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 35719916215592559188818421350400000000000000 + (-271443566070685002127099625673259 : Int) * 1) * (35719916215592559188818421350400000000000000 : Int) = (-271443566070685002127099625673259 : Int) * 1 * 35719916215592559188818421350400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) = N3.frac (-271443566070685002127099625673259) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 35719916215592559188818421350400000000000000 + (-271443566056516502565937078173703 : Int) * 1) * (35719916215592559188818421350400000000000000 : Int) = (-271443566056516502565937078173703 : Int) * 1 * 35719916215592559188818421350400000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) = N3.frac (-271443566056516502565937078173703) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
  have hBridge829 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge830 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge831 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge830.trans hBridge829
  have hInt832 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt833 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt834 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt835 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt836 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge837 : (((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge831 hBridge771).trans (N3.div hInt832 hInt835 hInt833 hInt834 hInt836)
  have hInt838 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt839 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt840 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt841 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt842 : (0 : Int) * 8 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge843 : ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge837 hBridge777).trans (N3.div hInt838 hInt841 hInt839 hInt840 hInt842)
  have hBridge844 : (q11RhoPQ 1) = ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge845 : (q11RhoPQ 1) = N3.frac (0) (1) := hBridge844.trans hBridge843
  have hInt846 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((146918991198436949001076228710369 : Int) * 1143037318898961894042189483212800 - (240342496302088686038949628269789 : Int) * 1143037318898961894042189483212800) * (57151865944948094702109474160640 : Int) = (-4671175255182586851893669977971 : Int) * 1143037318898961894042189483212800 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))) = N3.frac (-4671175255182586851893669977971) (57151865944948094702109474160640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (3484869874691956994031065497600 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((146918991201473056049896774603131 : Int) * 1143037318898961894042189483212800 - (240342496299576397065495862377027 : Int) * 1143037318898961894042189483212800) * (3484869874691956994031065497600 : Int) = (-284827759445437015291460633457 : Int) * 1143037318898961894042189483212800 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))) = N3.frac (-284827759445437015291460633457) (3484869874691956994031065497600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-4671175255182586851893669977971 : Int) * (1 : Int) = (0 : Int) * 1 * 57151865944948094702109474160640 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (3484869874691956994031065497600 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-284827759445437015291460633457 : Int) * (1 : Int) = (0 : Int) * 1 * 3484869874691956994031065497600 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-271443566070685002127099625673259 : Int) * 1 + (0 : Int) * 35719916215592559188818421350400000000000000) * (35719916215592559188818421350400000000000000 : Int) = (-271443566070685002127099625673259 : Int) * 35719916215592559188818421350400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) = N3.frac (-271443566070685002127099625673259) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-271443566056516502565937078173703 : Int) * 1 + (0 : Int) * 35719916215592559188818421350400000000000000) * (35719916215592559188818421350400000000000000 : Int) = (-271443566056516502565937078173703 : Int) * 35719916215592559188818421350400000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) = N3.frac (-271443566056516502565937078173703) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
  have hBridge880 : (107702656325 : Rat) = N3.frac (107702656325) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (107702656325 : Int)
  have hBridge881 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = (107702656325 : Rat) := by rfl
  have hBridge882 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (107702656325) (1) := hBridge881.trans hBridge880
  have hInt883 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt884 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt885 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt886 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt887 : (107702656325 : Int) * 1 * (120000000000 : Int) = (4308106253 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge888 : (((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (4308106253) (120000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge882 hBridge771).trans (N3.div hInt883 hInt886 hInt884 hInt885 hInt887)
  have hInt889 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt890 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt891 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt892 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt893 : (4308106253 : Int) * 8 * (15000000000 : Int) = (4308106253 : Int) * 120000000000 * (1 : Int) := by decide +kernel
  have hBridge894 : ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (4308106253) (15000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge888 hBridge777).trans (N3.div hInt889 hInt892 hInt890 hInt891 hInt893)
  have hBridge895 : (q11RhoPQ 2) = ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge896 : (q11RhoPQ 2) = N3.frac (4308106253) (15000000000) := hBridge895.trans hBridge894
  have hInt897 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (28575932972474047351054737080320 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((240342496299576397065495862377027 : Int) * 28575932972474047351054737080320 - (7718909344112868536420360965641 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (-68413877464938344391318576248613 : Int) * 1143037318898961894042189483212800 * 28575932972474047351054737080320 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))) = N3.frac (-68413877464938344391318576248613) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((240342496302088686038949628269789 : Int) * 571518659449480947021094741606400 - (154378186881001226241680336366439 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (-68413877459913766444411044463089 : Int) * 1143037318898961894042189483212800 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))) = N3.frac (-68413877459913766444411044463089) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (5715186594494809470210947416064000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-68413877464938344391318576248613 : Int) * (5715186594494809470210947416064000000000000 : Int) = (-98244751099558889910569012417235649292363 : Int) * 15000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)))) = N3.frac (-98244751099558889910569012417235649292363) (5715186594494809470210947416064000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (5715186594494809470210947416064000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-68413877459913766444411044463089 : Int) * (5715186594494809470210947416064000000000000 : Int) = (-98244751092343418019982932517898249531839 : Int) * 15000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)))) = N3.frac (-98244751092343418019982932517898249531839) (5715186594494809470210947416064000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (5715186594494809470210947416064000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-271443566070685002127099625673259 : Int) * 5715186594494809470210947416064000000000000 + (-98244751099558889910569012417235649292363 : Int) * 35719916215592559188818421350400000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-2456118778574746512046965318939289735002111 : Int) * 35719916215592559188818421350400000000000000 * 5715186594494809470210947416064000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) = N3.frac (-2456118778574746512046965318939289735002111) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (5715186594494809470210947416064000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-271443566056516502565937078173703 : Int) * 5715186594494809470210947416064000000000000 + (-98244751092343418019982932517898249531839 : Int) * 35719916215592559188818421350400000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-2456118778394359714725639323211204550990787 : Int) * 35719916215592559188818421350400000000000000 * 5715186594494809470210947416064000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) = N3.frac (-2456118778394359714725639323211204550990787) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
  have hBridge931 : (206939134529 : Rat) = N3.frac (206939134529) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (206939134529 : Int)
  have hBridge932 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = (206939134529 : Rat) := by rfl
  have hBridge933 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (206939134529) (1) := hBridge932.trans hBridge931
  have hInt934 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt935 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt936 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt937 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt938 : (206939134529 : Int) * 1 * (3000000000000 : Int) = (206939134529 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge939 : (((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (206939134529) (3000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge933 hBridge771).trans (N3.div hInt934 hInt937 hInt935 hInt936 hInt938)
  have hInt940 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt941 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt942 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt943 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt944 : (206939134529 : Int) * 8 * (375000000000 : Int) = (206939134529 : Int) * 3000000000000 * (1 : Int) := by decide +kernel
  have hBridge945 : ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (206939134529) (375000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge939 hBridge777).trans (N3.div hInt940 hInt943 hInt941 hInt942 hInt944)
  have hBridge946 : (q11RhoPQ 3) = ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge947 : (q11RhoPQ 3) = N3.frac (206939134529) (375000000000) := hBridge946.trans hBridge945
  have hInt948 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((154378186881001226241680336366439 : Int) * 142879664862370236755273685401600 - (44101442967636972466474949450043 : Int) * 571518659449480947021094741606400) * (571518659449480947021094741606400 : Int) = (-22027584989546663624219461433733 : Int) * 571518659449480947021094741606400 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))) = N3.frac (-22027584989546663624219461433733) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (28575932972474047351054737080320 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((7718909344112868536420360965641 : Int) * 571518659449480947021094741606400 - (176405771869291745379172914853791 : Int) * 28575932972474047351054737080320) * (571518659449480947021094741606400 : Int) = (-22027584987034374650765695540971 : Int) * 28575932972474047351054737080320 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))) = N3.frac (-22027584987034374650765695540971) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-22027584989546663624219461433733 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-1519456457833592694151820610751733501888919 : Int) * 375000000000 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)))) = N3.frac (-1519456457833592694151820610751733501888919) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-22027584987034374650765695540971 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-1519456457660295725534063220803751066762553 : Int) * 375000000000 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)))) = N3.frac (-1519456457660295725534063220803751066762553) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-2456118778574746512046965318939289735002111 : Int) * 71439832431185118377636842700800000000000000 + (-1519456457833592694151820610751733501888919 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-5495031694241931900350606540442756738779949 : Int) * 142879664862370236755273685401600000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) = N3.frac (-5495031694241931900350606540442756738779949) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-2456118778394359714725639323211204550990787 : Int) * 71439832431185118377636842700800000000000000 + (-1519456457660295725534063220803751066762553 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-5495031693714951165793765764818706684515893 : Int) * 142879664862370236755273685401600000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) = N3.frac (-5495031693714951165793765764818706684515893) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
  have hBridge982 : (260854191850 : Rat) = N3.frac (260854191850) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (260854191850 : Int)
  have hBridge983 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = (260854191850 : Rat) := by rfl
  have hBridge984 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = N3.frac (260854191850) (1) := hBridge983.trans hBridge982
  have hInt985 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt986 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt987 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt988 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt989 : (260854191850 : Int) * 1 * (60000000000 : Int) = (5217083837 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge990 : (((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (5217083837) (60000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge984 hBridge771).trans (N3.div hInt985 hInt988 hInt986 hInt987 hInt989)
  have hInt991 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt992 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt993 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt994 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt995 : (5217083837 : Int) * 8 * (7500000000 : Int) = (5217083837 : Int) * 60000000000 * (1 : Int) := by decide +kernel
  have hBridge996 : ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (5217083837) (7500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge990 hBridge777).trans (N3.div hInt991 hInt994 hInt992 hInt993 hInt995)
  have hBridge997 : (q11RhoPQ 4) = ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge998 : (q11RhoPQ 4) = N3.frac (5217083837) (7500000000) := hBridge997.trans hBridge996
  have hInt999 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((176405771869291745379172914853791 : Int) * 1143037318898961894042189483212800 - (375216325271737228503639918278193 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-22404781533153737745294088570611 : Int) * 571518659449480947021094741606400 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))) = N3.frac (-22404781533153737745294088570611) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((44101442967636972466474949450043 : Int) * 1143037318898961894042189483212800 - (375216325269224939530186152385431 : Int) * 142879664862370236755273685401600) * (1143037318898961894042189483212800 : Int) = (-22404781528129159798386556785087 : Int) * 142879664862370236755273685401600 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))) = N3.frac (-22404781528129159798386556785087) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (2857593297247404735105473708032000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-22404781533153737745294088570611 : Int) * (2857593297247404735105473708032000000000000 : Int) = (-38962541202710814942370204097793693771469 : Int) * 7500000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)))) = N3.frac (-38962541202710814942370204097793693771469) (2857593297247404735105473708032000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (2857593297247404735105473708032000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-22404781528129159798386556785087 : Int) * (2857593297247404735105473708032000000000000 : Int) = (-38962541193972933477517561360520023446273 : Int) * 7500000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)))) = N3.frac (-38962541193972933477517561360520023446273) (2857593297247404735105473708032000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (2857593297247404735105473708032000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-5495031694241931900350606540442756738779949 : Int) * 2857593297247404735105473708032000000000000 + (-38962541202710814942370204097793693771469 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-7443158754377472647469116745332441427353399 : Int) * 142879664862370236755273685401600000000000000 * 2857593297247404735105473708032000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) = N3.frac (-7443158754377472647469116745332441427353399) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (2857593297247404735105473708032000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-5495031693714951165793765764818706684515893 : Int) * 2857593297247404735105473708032000000000000 + (-38962541193972933477517561360520023446273 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-7443158753413597839669643832844707856829543 : Int) * 142879664862370236755273685401600000000000000 * 2857593297247404735105473708032000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) = N3.frac (-7443158753413597839669643832844707856829543) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
  have hBridge1033 : (321658806124 : Rat) = N3.frac (321658806124) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (321658806124 : Int)
  have hBridge1034 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = (321658806124 : Rat) := by rfl
  have hBridge1035 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = N3.frac (321658806124) (1) := hBridge1034.trans hBridge1033
  have hInt1036 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1037 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1038 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1039 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1040 : (321658806124 : Int) * 1 * (750000000000 : Int) = (80414701531 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1041 : (((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (80414701531) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1035 hBridge771).trans (N3.div hInt1036 hInt1039 hInt1037 hInt1038 hInt1040)
  have hInt1042 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1043 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1044 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1045 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1046 : (80414701531 : Int) * 8 * (93750000000 : Int) = (80414701531 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1047 : ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (80414701531) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1041 hBridge777).trans (N3.div hInt1042 hInt1045 hInt1043 hInt1044 hInt1046)
  have hBridge1048 : (q11RhoPQ 5) = ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1049 : (q11RhoPQ 5) = N3.frac (80414701531) (93750000000) := hBridge1048.trans hBridge1047
  have hInt1050 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((375216325269224939530186152385431 : Int) * 228607463779792378808437896642560 - (75940882193518272428029957760277 : Int) * 1143037318898961894042189483212800) * (571518659449480947021094741606400 : Int) = (-2244042849183211304981818207977 : Int) * 1143037318898961894042189483212800 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))) = N3.frac (-2244042849183211304981818207977) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((375216325271737228503639918278193 : Int) * 1143037318898961894042189483212800 - (379704410964555255091329242908623 : Int) * 1143037318898961894042189483212800) * (114303731889896189404218948321280 : Int) = (-448808569281802658768932463043 : Int) * 1143037318898961894042189483212800 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))) = N3.frac (-448808569281802658768932463043) (114303731889896189404218948321280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (17859958107796279594409210675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-2244042849183211304981818207977 : Int) * (17859958107796279594409210675200000000000000 : Int) = (-60151345313280928075405974858723912770929 : Int) * 93750000000 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)))) = N3.frac (-60151345313280928075405974858723912770929) (17859958107796279594409210675200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (3571991621559255918881842135040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-448808569281802658768932463043 : Int) * (3571991621559255918881842135040000000000000 : Int) = (-12030269047783765278181981303699844339611 : Int) * 93750000000 * 114303731889896189404218948321280 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)))) = N3.frac (-12030269047783765278181981303699844339611) (3571991621559255918881842135040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (17859958107796279594409210675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-7443158754377472647469116745332441427353399 : Int) * 17859958107796279594409210675200000000000000 + (-60151345313280928075405974858723912770929 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-7924369516883720072072364544202232729520831 : Int) * 142879664862370236755273685401600000000000000 * 17859958107796279594409210675200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) = N3.frac (-7924369516883720072072364544202232729520831) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (3571991621559255918881842135040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-7443158753413597839669643832844707856829543 : Int) * 3571991621559255918881842135040000000000000 + (-12030269047783765278181981303699844339611 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-7924369515324948450796923084992701630413983 : Int) * 142879664862370236755273685401600000000000000 * 3571991621559255918881842135040000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) = N3.frac (-7924369515324948450796923084992701630413983) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
  have hBridge1084 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1085 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1086 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1085.trans hBridge1084
  have hInt1087 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1088 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1089 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1090 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1091 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1092 : (((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1086 hBridge771).trans (N3.div hInt1087 hInt1090 hInt1088 hInt1089 hInt1091)
  have hInt1093 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1094 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1095 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1096 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1097 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1098 : ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1092 hBridge777).trans (N3.div hInt1093 hInt1096 hInt1094 hInt1095 hInt1097)
  have hBridge1099 : (q11RhoPQ 6) = ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1100 : (q11RhoPQ 6) = N3.frac (93749999999) (93750000000) := hBridge1099.trans hBridge1098
  have hInt1101 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((379704410964555255091329242908623 : Int) * 114303731889896189404218948321280 - (37015380907844424068804338169787 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (9550601886111014403285861210753 : Int) * 1143037318898961894042189483212800 * 114303731889896189404218948321280 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))) = N3.frac (9550601886111014403285861210753) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((75940882193518272428029957760277 : Int) * 285759329724740473510547370803200 - (92538452223410815371737543951277 : Int) * 228607463779792378808437896642560) * (1143037318898961894042189483212800 : Int) = (9550602073948100653199612996277 : Int) * 228607463779792378808437896642560 * 285759329724740473510547370803200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))) = N3.frac (9550602073948100653199612996277) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (9550601886111014403285861210753 : Int) * (35719916215592559188818421350400000000000000 : Int) = (298456308937785666140646158034935962929749 : Int) * 93750000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)))) = N3.frac (298456308937785666140646158034935962929749) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (9550602073948100653199612996277 : Int) * (35719916215592559188818421350400000000000000 : Int) = (298456314807694611387838539249256379001241 : Int) * 93750000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)))) = N3.frac (298456314807694611387838539249256379001241) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (28575932972474047351054737080320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-7924369516883720072072364544202232729520831 : Int) * 35719916215592559188818421350400000000000000 + (298456308937785666140646158034935962929749 : Int) * 142879664862370236755273685401600000000000000) * (28575932972474047351054737080320000000000000 : Int) = (-1346108856226515481501955982412497775560367 : Int) * 142879664862370236755273685401600000000000000 * 35719916215592559188818421350400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) = N3.frac (-1346108856226515481501955982412497775560367) (28575932972474047351054737080320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-7924369515324948450796923084992701630413983 : Int) * 35719916215592559188818421350400000000000000 + (298456314807694611387838539249256379001241 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-6730544256094170005245568927995676114409019 : Int) * 142879664862370236755273685401600000000000000 * 35719916215592559188818421350400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) = N3.frac (-6730544256094170005245568927995676114409019) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
  have hBridge1135 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1136 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1137 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1136.trans hBridge1135
  have hInt1138 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1139 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1140 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1141 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1142 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1143 : (((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1137 hBridge771).trans (N3.div hInt1138 hInt1141 hInt1139 hInt1140 hInt1142)
  have hInt1144 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1145 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1146 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1147 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1148 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1149 : ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1143 hBridge777).trans (N3.div hInt1144 hInt1147 hInt1145 hInt1146 hInt1148)
  have hBridge1150 : (q11RhoPQ 7) = ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1151 : (q11RhoPQ 7) = N3.frac (93749999999) (93750000000) := hBridge1150.trans hBridge1149
  have hInt1152 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((92538452223410815371737543951277 : Int) * 1143037318898961894042189483212800 - (350056637201181839574545043193827 : Int) * 285759329724740473510547370803200) * (1143037318898961894042189483212800 : Int) = (20097171692461421912405132611281 : Int) * 285759329724740473510547370803200 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) = N3.frac (20097171692461421912405132611281) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (114303731889896189404218948321280 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((37015380907844424068804338169787 : Int) * 285759329724740473510547370803200 - (87514159299353351528591098588671 : Int) * 114303731889896189404218948321280) * (571518659449480947021094741606400 : Int) = (10048585940515417286839493671593 : Int) * 114303731889896189404218948321280 * 285759329724740473510547370803200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) = N3.frac (10048585940515417286839493671593) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (20097171692461421912405132611281 : Int) * (35719916215592559188818421350400000000000000 : Int) = (628036615382720377531839920131729539129573 : Int) * 93750000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo)))) = N3.frac (628036615382720377531839920131729539129573) (35719916215592559188818421350400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (17859958107796279594409210675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (10048585940515417286839493671593 : Int) * (17859958107796279594409210675200000000000000 : Int) = (314018310637757261566895704808334752109469 : Int) * 93750000000 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi)))) = N3.frac (314018310637757261566895704808334752109469) (17859958107796279594409210675200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (28575932972474047351054737080320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (35719916215592559188818421350400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1346108856226515481501955982412497775560367 : Int) * 35719916215592559188818421350400000000000000 + (628036615382720377531839920131729539129573 : Int) * 28575932972474047351054737080320000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-4218397819601695897382420231535570721283543 : Int) * 28575932972474047351054737080320000000000000 * 35719916215592559188818421350400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))))) = N3.frac (-4218397819601695897382420231535570721283543) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (17859958107796279594409210675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-6730544256094170005245568927995676114409019 : Int) * 17859958107796279594409210675200000000000000 + (314018310637757261566895704808334752109469 : Int) * 142879664862370236755273685401600000000000000) * (142879664862370236755273685401600000000000000 : Int) = (-4218397770992111912710403289528998097533267 : Int) * 142879664862370236755273685401600000000000000 * 17859958107796279594409210675200000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))))) = N3.frac (-4218397770992111912710403289528998097533267) (142879664862370236755273685401600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
  have hBridge1186 : (2334546252656 : Rat) = N3.frac (2334546252656) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2334546252656 : Int)
  have hBridge1187 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = (2334546252656 : Rat) := by rfl
  have hBridge1188 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (2334546252656) (1) := hBridge1187.trans hBridge1186
  have hInt1189 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1190 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1191 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1192 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1193 : (2334546252656 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1194 : (((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1188 hBridge771).trans (N3.div hInt1189 hInt1192 hInt1190 hInt1191 hInt1193)
  have hInt1195 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1196 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1197 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1198 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1199 : (145909140791 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 187500000000 * (1 : Int) := by decide +kernel
  have hBridge1200 : ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1194 hBridge2).trans (N3.div hInt1195 hInt1198 hInt1196 hInt1197 hInt1199)
  have hBridge1201 : (q11RhoFQ 0) = ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1202 : (q11RhoFQ 0) = N3.frac (145909140791) (187500000000) := hBridge1201.trans hBridge1200
  have hInt1203 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-862635648196593449056717880701329 : Int) * 228607463779792378808437896642560 - (-169320828411600453271415012227929 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-878667154335184631756360700263013 : Int) * 571518659449480947021094741606400 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))) = N3.frac (-878667154335184631756360700263013) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-215658912048834326142497749438737 : Int) * 1143037318898961894042189483212800 - (-846604142072562371063964767032407 : Int) * 142879664862370236755273685401600) * (1143037318898961894042189483212800 : Int) = (-878667154318112238076017228477489 : Int) * 142879664862370236755273685401600 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))) = N3.frac (-878667154318112238076017228477489) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-878667154335184631756360700263013 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-42735189843439926813306107674818438182287761 : Int) * 187500000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)))) = N3.frac (-42735189843439926813306107674818438182287761) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-878667154318112238076017228477489 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-42735189842609587382257902916821185691717933 : Int) * 187500000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)))) = N3.frac (-42735189842609587382257902916821185691717933) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 71439832431185118377636842700800000000000000 + (-42735189843439926813306107674818438182287761 : Int) * 1) * (71439832431185118377636842700800000000000000 : Int) = (-42735189843439926813306107674818438182287761 : Int) * 1 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) = N3.frac (-42735189843439926813306107674818438182287761) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 71439832431185118377636842700800000000000000 + (-42735189842609587382257902916821185691717933 : Int) * 1) * (71439832431185118377636842700800000000000000 : Int) = (-42735189842609587382257902916821185691717933 : Int) * 1 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) = N3.frac (-42735189842609587382257902916821185691717933) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
  have hBridge1237 : (652078675810 : Rat) = N3.frac (652078675810) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (652078675810 : Int)
  have hBridge1238 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = (652078675810 : Rat) := by rfl
  have hBridge1239 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (652078675810) (1) := hBridge1238.trans hBridge1237
  have hInt1240 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1241 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1242 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1243 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1244 : (652078675810 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1245 : (((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1239 hBridge771).trans (N3.div hInt1240 hInt1243 hInt1241 hInt1242 hInt1244)
  have hInt1246 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1247 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1248 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1249 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1250 : (65207867581 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 300000000000 * (1 : Int) := by decide +kernel
  have hBridge1251 : ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1245 hBridge2).trans (N3.div hInt1246 hInt1249 hInt1247 hInt1248 hInt1250)
  have hBridge1252 : (q11RhoFQ 1) = ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1253 : (q11RhoFQ 1) = N3.frac (65207867581) (300000000000) := hBridge1252.trans hBridge1251
  have hInt1254 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-2275530324596818776258492065747457 : Int) * 142879664862370236755273685401600 - (-215658912048834326142497749438737 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (-550259028206144167118510070237561 : Int) * 1143037318898961894042189483212800 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))) = N3.frac (-550259028206144167118510070237561) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-455106064918861297457007659970939 : Int) * 571518659449480947021094741606400 - (-862635648196593449056717880701329 : Int) * 228607463779792378808437896642560) * (1143037318898961894042189483212800 : Int) = (-550259028201119589171602538452037 : Int) * 228607463779792378808437896642560 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))) = N3.frac (-550259028201119589171602538452037) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (114303731889896189404218948321280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-550259028206144167118510070237561 : Int) * (114303731889896189404218948321280000000000000 : Int) = (-11960405948838664273353112998021962300136647 : Int) * 300000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)))) = N3.frac (-11960405948838664273353112998021962300136647) (114303731889896189404218948321280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (114303731889896189404218948321280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-550259028201119589171602538452037 : Int) * (114303731889896189404218948321280000000000000 : Int) = (-11960405948729450268882326604314629805237499 : Int) * 300000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)))) = N3.frac (-11960405948729450268882326604314629805237499) (114303731889896189404218948321280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (114303731889896189404218948321280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (13939479498767827976124261990400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-42735189843439926813306107674818438182287761 : Int) * 114303731889896189404218948321280000000000000 + (-11960405948838664273353112998021962300136647 : Int) * 71439832431185118377636842700800000000000000) * (13939479498767827976124261990400000000000000 : Int) = (-9797159719310066728614986009479446755097203 : Int) * 71439832431185118377636842700800000000000000 * 114303731889896189404218948321280000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) = N3.frac (-9797159719310066728614986009479446755097203) (13939479498767827976124261990400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (114303731889896189404218948321280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-42735189842609587382257902916821185691717933 : Int) * 114303731889896189404218948321280000000000000 + (-11960405948729450268882326604314629805237499 : Int) * 71439832431185118377636842700800000000000000) * (571518659449480947021094741606400000000000000 : Int) = (-401683548484523950402474856356142634559930959 : Int) * 71439832431185118377636842700800000000000000 * 114303731889896189404218948321280000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) = N3.frac (-401683548484523950402474856356142634559930959) (571518659449480947021094741606400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
  have hBridge1288 : (13375071534 : Rat) = N3.frac (13375071534) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13375071534 : Int)
  have hBridge1289 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = (13375071534 : Rat) := by rfl
  have hBridge1290 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (13375071534) (1) := hBridge1289.trans hBridge1288
  have hInt1291 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1292 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1293 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1294 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1295 : (13375071534 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1296 : (((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1290 hBridge771).trans (N3.div hInt1291 hInt1294 hInt1292 hInt1293 hInt1295)
  have hInt1297 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1298 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1299 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1300 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1301 : (2229178589 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 500000000000 * (1 : Int) := by decide +kernel
  have hBridge1302 : ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1296 hBridge2).trans (N3.div hInt1297 hInt1300 hInt1298 hInt1299 hInt1301)
  have hBridge1303 : (q11RhoFQ 2) = ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1304 : (q11RhoFQ 2) = N3.frac (2229178589) (500000000000) := hBridge1303.trans hBridge1302
  have hInt1305 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-332532774842151102882457790927007 : Int) * 228607463779792378808437896642560 - (-455106064918861297457007659970939 : Int) * 142879664862370236755273685401600) * (1143037318898961894042189483212800 : Int) = (-384731874142902335774624027561361 : Int) * 142879664862370236755273685401600 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))) = N3.frac (-384731874142902335774624027561361) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-1330131099367348267043104280761647 : Int) * 1143037318898961894042189483212800 - (-2275530324596818776258492065747457 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-384731874137877757827716495775837 : Int) * 571518659449480947021094741606400 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))) = N3.frac (-384731874137877757827716495775837) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-384731874142902335774624027561361 : Int) * (571518659449480947021094741606400000000000000 : Int) = (-857636056345200613226880611764731824899629 : Int) * 500000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)))) = N3.frac (-857636056345200613226880611764731824899629) (571518659449480947021094741606400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-384731874137877757827716495775837 : Int) * (571518659449480947021094741606400000000000000 : Int) = (-857636056333999931648872763145604783953993 : Int) * 500000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)))) = N3.frac (-857636056333999931648872763145604783953993) (571518659449480947021094741606400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (13939479498767827976124261990400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-9797159719310066728614986009479446755097203 : Int) * 571518659449480947021094741606400000000000000 + (-857636056345200613226880611764731824899629 : Int) * 13939479498767827976124261990400000000000000) * (71439832431185118377636842700800000000000000 : Int) = (-50317648068507242060805163375052756097985619 : Int) * 13939479498767827976124261990400000000000000 * 571518659449480947021094741606400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))))) = N3.frac (-50317648068507242060805163375052756097985619) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (571518659449480947021094741606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-401683548484523950402474856356142634559930959 : Int) * 571518659449480947021094741606400000000000000 + (-857636056333999931648872763145604783953993 : Int) * 571518659449480947021094741606400000000000000) * (71439832431185118377636842700800000000000000 : Int) = (-50317648067607243791765466139911029917985619 : Int) * 571518659449480947021094741606400000000000000 * 571518659449480947021094741606400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))))) = N3.frac (-50317648067607243791765466139911029917985619) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
  have hBridge1339 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge1340 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge1341 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge1340.trans hBridge1339
  have hInt1342 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1343 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1344 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1345 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1346 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1347 : (((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1341 hBridge771).trans (N3.div hInt1342 hInt1345 hInt1343 hInt1344 hInt1346)
  have hInt1348 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1349 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1350 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1351 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1352 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge1353 : ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1347 hBridge2).trans (N3.div hInt1348 hInt1351 hInt1349 hInt1350 hInt1352)
  have hBridge1354 : (q11RhoFQ 3) = ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1355 : (q11RhoFQ 3) = N3.frac (0) (1) := hBridge1354.trans hBridge1353
  have hInt1356 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-2952893575813507220240679479735673 : Int) * 571518659449480947021094741606400 - (-1330131099367348267043104280761647 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (-292631377078810686154470918212379 : Int) * 1143037318898961894042189483212800 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo))) = N3.frac (-292631377078810686154470918212379) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-2952893575795804207081589093842911 : Int) * 142879664862370236755273685401600 - (-332532774842151102882457790927007 : Int) * 1143037318898961894042189483212800) * (228607463779792378808437896642560 : Int) = (-58526275411719076804385353285371 : Int) * 1143037318898961894042189483212800 * 142879664862370236755273685401600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi))) = N3.frac (-58526275411719076804385353285371) (228607463779792378808437896642560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-292631377078810686154470918212379 : Int) * (1 : Int) = (0 : Int) * 1 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-58526275411719076804385353285371 : Int) * (1 : Int) = (0 : Int) * 1 * 228607463779792378808437896642560 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-50317648068507242060805163375052756097985619 : Int) * 1 + (0 : Int) * 71439832431185118377636842700800000000000000) * (71439832431185118377636842700800000000000000 : Int) = (-50317648068507242060805163375052756097985619 : Int) * 71439832431185118377636842700800000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo))))) = N3.frac (-50317648068507242060805163375052756097985619) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-50317648067607243791765466139911029917985619 : Int) * 1 + (0 : Int) * 71439832431185118377636842700800000000000000) * (71439832431185118377636842700800000000000000 : Int) = (-50317648067607243791765466139911029917985619 : Int) * 71439832431185118377636842700800000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi))))) = N3.frac (-50317648067607243791765466139911029917985619) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (57151865944948094702109474160640 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((1529301715701831328342703894301 : Int) * 1143037318898961894042189483212800 - (350056637201181839574545043193827 : Int) * 57151865944948094702109474160640) * (1143037318898961894042189483212800 : Int) = (-319470602887145213007690965307807 : Int) * 57151865944948094702109474160640 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) = N3.frac (-319470602887145213007690965307807) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (285759329724740473510547370803200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((15293017158536366807837311889391 : Int) * 285759329724740473510547370803200 - (87514159299353351528591098588671 : Int) * 571518659449480947021094741606400) * (571518659449480947021094741606400 : Int) = (-159735301440170336249344885287951 : Int) * 571518659449480947021094741606400 * 285759329724740473510547370803200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) = N3.frac (-159735301440170336249344885287951) (571518659449480947021094741606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-125242811134324483907482621293831 : Int) * 1143037318898961894042189483212800 - (131337633685927591094911447813179 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-381823255954576558909876690400841 : Int) * 571518659449480947021094741606400 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo))) = N3.frac (-381823255954576558909876690400841) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (11430373188989618940421894832128 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-2504856222661366788415114766949 : Int) * 1143037318898961894042189483212800 - (131337633683415302121457681920417 : Int) * 11430373188989618940421894832128) * (1143037318898961894042189483212800 : Int) = (-381823255949551980962969158615317 : Int) * 11430373188989618940421894832128 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi))) = N3.frac (-381823255949551980962969158615317) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-319470602887145213007690965307807 : Int) * 1143037318898961894042189483212800 + (-381823255954576558909876690400841 : Int) * 1143037318898961894042189483212800) * (142879664862370236755273685401600 : Int) = (-87661732355215221489695956963581 : Int) * 1143037318898961894042189483212800 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) = N3.frac (-87661732355215221489695956963581) (142879664862370236755273685401600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-159735301440170336249344885287951 : Int) * 1143037318898961894042189483212800 + (-381823255949551980962969158615317 : Int) * 571518659449480947021094741606400) * (1143037318898961894042189483212800 : Int) = (-701293858829892653461658929191219 : Int) * 571518659449480947021094741606400 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) = N3.frac (-701293858829892653461658929191219) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (41542886193894827294720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-5238180753667800000 : Int) * (157148464642155793327314923 : Int) * (41542886193894827294720000000000000000 : Int) = (-100386836945973811429587621660031454217 : Int) * 5197931927336694089 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-100386836945973811429587621660031454217) (41542886193894827294720000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (13626066671597503352668160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-5238180753667800000 : Int) * (1257187716482548928405104471 : Int) * (13626066671597503352668160000000000000000 : Int) = (-32926882501132293071097197006676877143669 : Int) * 5197931927336694089 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-32926882501132293071097197006676877143669) (13626066671597503352668160000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (11430373188989618940421894832128 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-846604142072562371063964767032407 : Int) * 11430373188989618940421894832128 - (-2504856222661366788415114766949 : Int) * 1143037318898961894042189483212800) * (1143037318898961894042189483212800 : Int) = (-596118519806425692222453290337507 : Int) * 1143037318898961894042189483212800 * 11430373188989618940421894832128 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo))) = N3.frac (-596118519806425692222453290337507) (1143037318898961894042189483212800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (228607463779792378808437896642560 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (571518659449480947021094741606400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (27878958997535655952248523980800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-169320828411600453271415012227929 : Int) * 571518659449480947021094741606400 - (-125242811134324483907482621293831 : Int) * 228607463779792378808437896642560) * (27878958997535655952248523980800 : Int) = (-14539476092423251183953898013463 : Int) * 228607463779792378808437896642560 * 571518659449480947021094741606400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi))) = N3.frac (-14539476092423251183953898013463) (27878958997535655952248523980800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (41542886193894827294720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-100386836945973811429587621660031454217 : Int) * 1143037318898961894042189483212800 + (-596118519806425692222453290337507 : Int) * 41542886193894827294720000000000000000) * (6976546135857921716566097920000000000000000 : Int) = (-20496982549349449184120411464506677793432987 : Int) * 41542886193894827294720000000000000000 * 1143037318898961894042189483212800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) = N3.frac (-20496982549349449184120411464506677793432987) (6976546135857921716566097920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (13626066671597503352668160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (27878958997535655952248523980800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-32926882501132293071097197006676877143669 : Int) * 27878958997535655952248523980800 + (-14539476092423251183953898013463 : Int) * 13626066671597503352668160000000000000000) * (6976546135857921716566097920000000000000000 : Int) = (-20496982540465923618698821865416504212792903 : Int) * 13626066671597503352668160000000000000000 * 27878958997535655952248523980800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) = N3.frac (-20496982540465923618698821865416504212792903) (6976546135857921716566097920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-20496982549349449184120411464506677793432987 : Int) * 1 + (0 : Int) * 6976546135857921716566097920000000000000000) * (6976546135857921716566097920000000000000000 : Int) = (-20496982549349449184120411464506677793432987 : Int) * 6976546135857921716566097920000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat)) = N3.frac (-20496982549349449184120411464506677793432987) (6976546135857921716566097920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-20496982540465923618698821865416504212792903 : Int) * 1 + (0 : Int) * 6976546135857921716566097920000000000000000) * (6976546135857921716566097920000000000000000 : Int) = (-20496982540465923618698821865416504212792903 : Int) * 6976546135857921716566097920000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat)) = N3.frac (-20496982540465923618698821865416504212792903) (6976546135857921716566097920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (142879664862370236755273685401600 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-87661732355215221489695956963581 : Int) * 6976546135857921716566097920000000000000000 - (-20496982540465923618698821865416504212792903 : Int) * 142879664862370236755273685401600) * (6976546135857921716566097920000000000000000 : Int) = (16216624515308930381897261466804150697167903 : Int) * 142879664862370236755273685401600 * 6976546135857921716566097920000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat))) = N3.frac (16216624515308930381897261466804150697167903) (6976546135857921716566097920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (1143037318898961894042189483212800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (10634978865637075787448320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-701293858829892653461658929191219 : Int) * 6976546135857921716566097920000000000000000 - (-20496982549349449184120411464506677793432987 : Int) * 1143037318898961894042189483212800) * (10634978865637075787448320000000000000000 : Int) = (24720464213818071885128758920376987826427 : Int) * 1143037318898961894042189483212800 * 6976546135857921716566097920000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat))) = N3.frac (24720464213818071885128758920376987826427) (10634978865637075787448320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-4218397819601695897382420231535570721283543 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-4218397819601695897382420231535570721283543 : Int) * 1 * 142879664862370236755273685401600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo)))))) = N3.frac (-4218397819601695897382420231535570721283543) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (142879664862370236755273685401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-4218397770992111912710403289528998097533267 : Int) * (71439832431185118377636842700800000000000000 : Int) = (-4218397770992111912710403289528998097533267 : Int) * 1 * 142879664862370236755273685401600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi)))))) = N3.frac (-4218397770992111912710403289528998097533267) (71439832431185118377636842700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (6976546135857921716566097920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (1785995810779627959440921067520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((16216624515308930381897261466804150697167903 : Int) * 71439832431185118377636842700800000000000000 - (-4218397770992111912710403289528998097533267 : Int) * 6976546135857921716566097920000000000000000) * (1785995810779627959440921067520000000000000000 : Int) = (4256915820193888975583459017740087530913314843 : Int) * 6976546135857921716566097920000000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))))))) = N3.frac (4256915820193888975583459017740087530913314843) (1785995810779627959440921067520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (10634978865637075787448320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (1785995810779627959440921067520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((24720464213818071885128758920376987826427 : Int) * 71439832431185118377636842700800000000000000 - (-4218397819601695897382420231535570721283543 : Int) * 10634978865637075787448320000000000000000) * (1785995810779627959440921067520000000000000000 : Int) = (4256915823701794117535543763840819095650933247 : Int) * 10634978865637075787448320000000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))))))) = N3.frac (4256915823701794117535543763840819095650933247) (1785995810779627959440921067520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (1785995810779627959440921067520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((4256915820193888975583459017740087530913314843 : Int) * 71439832431185118377636842700800000000000000 - (-50317648067607243791765466139911029917985619 : Int) * 1785995810779627959440921067520000000000000000) * (892997905389813979720460533760000000000000000 : Int) = (2757428510942035035188797835618931639431477659 : Int) * 1785995810779627959440921067520000000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)))))) = N3.frac (2757428510942035035188797835618931639431477659) (892997905389813979720460533760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (1785995810779627959440921067520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (71439832431185118377636842700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((4256915823701794117535543763840819095650933247 : Int) * 71439832431185118377636842700800000000000000 - (-50317648068507242060805163375052756097985619 : Int) * 1785995810779627959440921067520000000000000000) * (892997905389813979720460533760000000000000000 : Int) = (2757428512707237584527836424108568999050286861 : Int) * 1785995810779627959440921067520000000000000000 * 71439832431185118377636842700800000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)))))) = N3.frac (2757428512707237584527836424108568999050286861) (892997905389813979720460533760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (18267118487 : Int) * (68719476736 : Int) = (18267118487 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G021082FS48.d.lo) = N3.frac (18267118487) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (146136948757 : Int) * (549755813888 : Int) = (146136948757 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G021082FS48.d.hi) = N3.frac (146136948757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((2757428510942035035188797835618931639431477659 : Int) * 549755813888 - (146136948757 : Int) * 892997905389813979720460533760000000000000000) * (892997905389813979720460533760000000000000000 : Int) = (2520050413533417312823179773939869139431477659 : Int) * 892997905389813979720460533760000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G021082FS48.d.hi)) = N3.frac (2520050413533417312823179773939869139431477659) (892997905389813979720460533760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((2757428512707237584527836424108568999050286861 : Int) * 68719476736 - (18267118487 : Int) * 892997905389813979720460533760000000000000000) * (892997905389813979720460533760000000000000000 : Int) = (2520050416697188421361247615751068999050286861 : Int) * 892997905389813979720460533760000000000000000 * 68719476736 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G021082FS48.d.lo)) = N3.frac (2520050416697188421361247615751068999050286861) (892997905389813979720460533760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G021082D.lo = N3.frac (2520050413533417312823179773939869139431477659) (892997905389813979720460533760000000000000000) := by simp only [q11EdgeS005G021082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G021082D.hi = N3.frac (2520050416697188421361247615751068999050286861) (892997905389813979720460533760000000000000000) := by simp only [q11EdgeS005G021082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (2520050413533417312823179773939869139431477659 : Int) * 892997905389813979720460533760000000000000000 = (2520050413533417312823179773939869139431477659 : Int) * 892997905389813979720460533760000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.lo)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G021082FS48.d.hi)) = q11EdgeS005G021082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (892997905389813979720460533760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (2520050416697188421361247615751068999050286861 : Int) * 892997905389813979720460533760000000000000000 = (2520050416697188421361247615751068999050286861 : Int) * 892997905389813979720460533760000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E2.l.hi) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E2.a.hi)))) - (((q11EdgeS005G021082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * q11EdgeS005G021082E0.l.lo) + (q11EdgeS005G021082Yp * q11EdgeS005G021082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 0 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 5 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 6 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 7 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082PE.getD 8 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 0 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 1 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 2 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 4 dflt).l.hi) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G021082Xp * (q11EdgeS005G021082FE.getD 3 dflt).l.lo) + (q11EdgeS005G021082Yp * (q11EdgeS005G021082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G021082FS48.d.lo)) = q11EdgeS005G021082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G021082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G021082C q11LiteralS005G021082S = q11EdgeS005G021082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G021082C q11LiteralS005G021082S q11EdgeS005G021082X q11EdgeS005G021082Y q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 q11EdgeS005G021082W
    q11EdgeS005G021082X_exact q11EdgeS005G021082Y_exact q11EdgeS005G021082PE_exact q11EdgeS005G021082FE_exact q11EdgeS005G021082E0_exact q11EdgeS005G021082E2_exact q11LiteralS005G021082FS48_exact q11EdgeS005G021082WCore_exact
theorem q11EdgeS005G021082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G021082C q11LiteralS005G021082S = (q11EdgeS005G021082W, q11EdgeS005G021082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G021082C q11LiteralS005G021082S q11EdgeS005G021082X q11EdgeS005G021082Y q11EdgeS005G021082Xp q11EdgeS005G021082Yp q11EdgeS005G021082PE q11EdgeS005G021082FE q11EdgeS005G021082E0 q11EdgeS005G021082E2 q11LiteralS005G021082FS48 q11EdgeS005G021082W q11EdgeS005G021082D
    q11EdgeS005G021082X_exact q11EdgeS005G021082Y_exact q11EdgeS005G021082Xp_exact q11EdgeS005G021082Yp_exact q11EdgeS005G021082PE_exact q11EdgeS005G021082FE_exact q11EdgeS005G021082E0_exact q11EdgeS005G021082E2_exact q11LiteralS005G021082FS48_exact q11EdgeS005G021082WCore_exact q11EdgeS005G021082DCore_exact
def q11EdgeS005G021082TAtanMagnitude : Rat := ((2048885533 : Rat) / 1000000000)
def q11EdgeS005G021082TAtanReduced : Rat := ((1000000000 : Rat) / 2048885533)
def q11EdgeS005G021082TAtanRatio : Rat := ((-48885533 : Rat) / 5097771066)
def q11EdgeS005G021082TAtanDown : Rat := ((-10543865401 : Rat) / 1099511627776)
def q11EdgeS005G021082TAtanUp : Rat := ((-1317983175 : Rat) / 137438953472)
def q11EdgeS005G021082TAtanIndex : Nat := 2
theorem q11EdgeS005G021082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G021082T = q11EdgeS005G021082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G021082T = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (2048885533 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G021082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082TAtanMagnitude = N3.frac (2048885533) (1000000000) := by simp only [q11EdgeS005G021082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2048885533 : Int) * 1000000000 = (2048885533 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G021082T = q11EdgeS005G021082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G021082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082TAtanMagnitude = q11EdgeS005G021082TAtanReduced := by
  have hBridge1 : q11EdgeS005G021082TAtanMagnitude = N3.frac (2048885533) (1000000000) := by simp only [q11EdgeS005G021082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G021082TAtanReduced = N3.frac (1000000000) (2048885533) := by simp only [q11EdgeS005G021082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (2048885533 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G021082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (2048885533 : Int) = (1000000000 : Int) * 1 * (2048885533 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G021082TAtanMagnitude) = N3.frac (1000000000) (2048885533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G021082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G021082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G021082TAtanMagnitude) = N3.frac (1000000000) (2048885533) := hBridge14.trans hBridge13
  have hInt16 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 2048885533 = (1000000000 : Int) * 2048885533 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G021082TAtanMagnitude) = q11EdgeS005G021082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G021082TAtanIndex_exact : atIdx q11EdgeS005G021082TAtanReduced = q11EdgeS005G021082TAtanIndex := by
  have hBridge1 : q11EdgeS005G021082TAtanReduced = N3.frac (1000000000) (2048885533) := by simp only [q11EdgeS005G021082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hBridge10 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge17 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge19 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge25 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hInt26 : 0 < (8 : Int) := by decide +kernel
  have hInt27 : 0 < (2048885533 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 2048885533 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (2048885533 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 2048885533 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (2048885533 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1000000000 : Int) * 8 < (5 : Int) * 2048885533 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G021082TAtanIndex]
theorem q11EdgeS005G021082TAtanRatio_exact : (q11EdgeS005G021082TAtanReduced - (q11EdgeS005G021082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082TAtanReduced * ((q11EdgeS005G021082TAtanIndex : Rat) / 4)) = q11EdgeS005G021082TAtanRatio := by
  have hBridge1 : q11EdgeS005G021082TAtanReduced = N3.frac (1000000000) (2048885533) := by simp only [q11EdgeS005G021082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G021082TAtanRatio = N3.frac (-48885533) (5097771066) := by simp only [q11EdgeS005G021082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G021082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G021082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4097771066 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 2 - (1 : Int) * 2048885533) * (4097771066 : Int) = (-48885533 : Int) * 2048885533 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G021082TAtanReduced - ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-48885533) (4097771066) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (2048885533 : Int) = (500000000 : Int) * 2048885533 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G021082TAtanReduced * ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (2048885533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2048885533 + (500000000 : Int) * 1) * (2048885533 : Int) = (2548885533 : Int) * 1 * 2048885533 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G021082TAtanReduced * ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2548885533) (2048885533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4097771066 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2048885533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5097771066 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2548885533 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-48885533 : Int) * 2048885533 * (5097771066 : Int) = (-48885533 : Int) * 4097771066 * (2548885533 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G021082TAtanReduced - ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082TAtanReduced * ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-48885533) (5097771066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (5097771066 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5097771066 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-48885533 : Int) * 5097771066 = (-48885533 : Int) * 5097771066 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082TAtanReduced - ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082TAtanReduced * ((q11EdgeS005G021082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082TAtanDown_exact : rdn q11EdgeS005G021082TAtanRatio = q11EdgeS005G021082TAtanDown := by
  have hBridge1 : q11EdgeS005G021082TAtanRatio = N3.frac (-48885533) (5097771066) := by simp only [q11EdgeS005G021082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (5097771066 : Nat) := by decide +kernel
  have hInt3 : (-10543865401 : Int) * 5097771066 ≤ (-48885533 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-48885533 : Int) * 1099511627776 < ((-10543865401 : Int)+1) * 5097771066 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G021082TAtanRatio * (1099511627776 : Rat)⌋ = (-10543865401 : Int) := N3.floor_mul (-10543865401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G021082TAtanRatio) = N3.frac (-10543865401) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-10543865401 : Int) * 1099511627776 = (-10543865401 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G021082TAtanRatio) = q11EdgeS005G021082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G021082TAtanUp_exact : rup q11EdgeS005G021082TAtanRatio = q11EdgeS005G021082TAtanUp := by
  have hBridge1 : q11EdgeS005G021082TAtanRatio = N3.frac (-48885533) (5097771066) := by simp only [q11EdgeS005G021082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G021082TAtanRatio) = N3.frac (48885533) (5097771066) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-48885533) (5097771066))
  have hInt3 : 0 < (5097771066 : Nat) := by decide +kernel
  have hInt4 : (10543865400 : Int) * 5097771066 ≤ (48885533 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (48885533 : Int) * 1099511627776 < ((10543865400 : Int)+1) * 5097771066 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G021082TAtanRatio) * (1099511627776 : Rat)⌋ = (10543865400 : Int) := N3.floor_mul (10543865400 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G021082TAtanRatio) = N3.frac (-10543865400) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082TAtanUp = N3.frac (-1317983175) (137438953472) := by simp only [q11EdgeS005G021082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10543865400 : Int) * 137438953472 = (-1317983175 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G021082TAtanRatio) = q11EdgeS005G021082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G021082TAtanH0 : Rat := ((8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G021082TAtanH1 : Rat := ((2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G021082TAtanH2 : Rat := ((1224344594209769605272684305264499210025083856010935936802234455614680323093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082TAtanH3 : Rat := ((144678314072239331704417197996768650673473988218335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082TAtanH4 : Rat := ((13297183457882571277750727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082TAtanP1 : Rat := ((111173097594404890801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082TAtanP2 : Rat := ((12359457628735074517905135602148734421601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082TAtanP3 : Rat := ((1374039189173276488849154245669834507152202733129092300592401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082TAtanP4 : Rat := ((152756192876497631099482436143576565196162535537372410927924007805772984015403201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082TAtanP5 : Rat := ((16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082TAtanP6 : Rat := ((1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082TAtanH6_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 6 0 = q11EdgeS005G021082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G021082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G021082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G021082TAtanH5_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 5 1 = q11EdgeS005G021082TAtanH5 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-111173097594404890801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH6)) = q11EdgeS005G021082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 5 0 q11EdgeS005G021082TAtanH6 q11EdgeS005G021082TAtanH5
    q11EdgeS005G021082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7096b67c0e08108b : q11EdgeS005G021082TAtanH4 = N3.frac (13297183457882571277750727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanH4_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 4 2 = q11EdgeS005G021082TAtanH4 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-111173097594404890801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-111173097594404890801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH5) = N3.frac (-111173097594404890801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-111173097594404890801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297183457882571277750727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH5)) = N3.frac (13297183457882571277750727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH4 = N3.frac (13297183457882571277750727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7096b67c0e08108b
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13297183457882571277750727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297183457882571277750727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH5)) = q11EdgeS005G021082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 4 1 q11EdgeS005G021082TAtanH5 q11EdgeS005G021082TAtanH4
    q11EdgeS005G021082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_190773c3c49b646a : q11EdgeS005G021082TAtanH3 = N3.frac (144678314072239331704417197996768650673473988218335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanH3_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 3 3 = q11EdgeS005G021082TAtanH3 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH4 = N3.frac (13297183457882571277750727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7096b67c0e08108b
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-111173097594404890801 : Int) * (13297183457882571277750727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1478289074293885392514348877624038923333362327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH4) = N3.frac (-1478289074293885392514348877624038923333362327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1478289074293885392514348877624038923333362327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678314072239331704417197996768650673473988218335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH4)) = N3.frac (144678314072239331704417197996768650673473988218335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH3 = N3.frac (144678314072239331704417197996768650673473988218335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_190773c3c49b646a
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144678314072239331704417197996768650673473988218335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678314072239331704417197996768650673473988218335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH4)) = q11EdgeS005G021082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 3 2 q11EdgeS005G021082TAtanH4 q11EdgeS005G021082TAtanH3
    q11EdgeS005G021082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3dfb5a22d4d75972 : q11EdgeS005G021082TAtanH2 = N3.frac (1224344594209769605272684305264499210025083856010935936802234455614680323093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanH2_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 2 4 = q11EdgeS005G021082TAtanH2 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH3 = N3.frac (144678314072239331704417197996768650673473988218335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_190773c3c49b646a
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-111173097594404890801 : Int) * (144678314072239331704417197996768650673473988218335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-16084336330147025708172550068664288672496904773600235207728376221036335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH3) = N3.frac (-16084336330147025708172550068664288672496904773600235207728376221036335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-16084336330147025708172550068664288672496904773600235207728376221036335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224344594209769605272684305264499210025083856010935936802234455614680323093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH3)) = N3.frac (1224344594209769605272684305264499210025083856010935936802234455614680323093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH2 = N3.frac (1224344594209769605272684305264499210025083856010935936802234455614680323093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3dfb5a22d4d75972
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1224344594209769605272684305264499210025083856010935936802234455614680323093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224344594209769605272684305264499210025083856010935936802234455614680323093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH3)) = q11EdgeS005G021082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 2 3 q11EdgeS005G021082TAtanH3 q11EdgeS005G021082TAtanH2
    q11EdgeS005G021082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d2f7b1215565d212 : q11EdgeS005G021082TAtanH1 = N3.frac (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanH1_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 1 5 = q11EdgeS005G021082TAtanH1 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH2 = N3.frac (1224344594209769605272684305264499210025083856010935936802234455614680323093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3dfb5a22d4d75972
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-111173097594404890801 : Int) * (1224344594209769605272684305264499210025083856010935936802234455614680323093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-136114181061264769498684602829026569631433222314348547865949063927531858905653167801618063567493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH2) = N3.frac (-136114181061264769498684602829026569631433222314348547865949063927531858905653167801618063567493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-136114181061264769498684602829026569631433222314348547865949063927531858905653167801618063567493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH2)) = N3.frac (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH1 = N3.frac (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2f7b1215565d212
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH2)) = q11EdgeS005G021082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 1 4 q11EdgeS005G021082TAtanH2 q11EdgeS005G021082TAtanH1
    q11EdgeS005G021082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_48ad091d19cbd8cd : q11EdgeS005G021082TAtanH0 = N3.frac (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanH0_exact : hsum (-q11EdgeS005G021082TAtanDown ^ 2) 0 6 = q11EdgeS005G021082TAtanH0 := by
  have hBridge1 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (-111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082TAtanH1 = N3.frac (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2f7b1215565d212
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-111173097594404890801 : Int) * (2466928912307589880396751386023003665796492290099619600740967107970736251417734182108719592348177787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-274256128726430794343589108103943488933097911268783847921779610358313906940758407975318715737102944087044191653068837387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH1) = N3.frac (-274256128726430794343589108103943488933097911268783847921779610358313906940758407975318715737102944087044191653068837387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-274256128726430794343589108103943488933097911268783847921779610358313906940758407975318715737102944087044191653068837387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH1)) = N3.frac (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082TAtanH0 = N3.frac (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48ad091d19cbd8cd
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G021082TAtanDown ^ 2)) * q11EdgeS005G021082TAtanH1)) = q11EdgeS005G021082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G021082TAtanDown ^ 2) 0 5 q11EdgeS005G021082TAtanH1 q11EdgeS005G021082TAtanH0
    q11EdgeS005G021082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G021082TAtanP0_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G021082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_9391cab5929e1a75 : q11EdgeS005G021082TAtanP1 = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP1_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082TAtanP1 := by
  have hBridge1 : q11EdgeS005G021082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP0 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP1 = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9391cab5929e1a75
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111173097594404890801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (111173097594404890801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP0 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 0 q11EdgeS005G021082TAtanP0 q11EdgeS005G021082TAtanP1 q11EdgeS005G021082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_65fabd443a9a8408 : q11EdgeS005G021082TAtanP2 = N3.frac (12359457628735074517905135602148734421601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP2_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082TAtanP2 := by
  have hBridge1 : q11EdgeS005G021082TAtanP1 = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9391cab5929e1a75
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (111173097594404890801 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12359457628735074517905135602148734421601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP1 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (12359457628735074517905135602148734421601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP2 = N3.frac (12359457628735074517905135602148734421601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65fabd443a9a8408
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12359457628735074517905135602148734421601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12359457628735074517905135602148734421601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP1 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 1 q11EdgeS005G021082TAtanP1 q11EdgeS005G021082TAtanP2 q11EdgeS005G021082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_c41ad30b4b77e47a : q11EdgeS005G021082TAtanP3 = N3.frac (1374039189173276488849154245669834507152202733129092300592401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP3_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082TAtanP3 := by
  have hBridge1 : q11EdgeS005G021082TAtanP2 = N3.frac (12359457628735074517905135602148734421601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65fabd443a9a8408
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (12359457628735074517905135602148734421601 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1374039189173276488849154245669834507152202733129092300592401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP2 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (1374039189173276488849154245669834507152202733129092300592401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP3 = N3.frac (1374039189173276488849154245669834507152202733129092300592401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c41ad30b4b77e47a
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1374039189173276488849154245669834507152202733129092300592401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1374039189173276488849154245669834507152202733129092300592401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP2 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 2 q11EdgeS005G021082TAtanP2 q11EdgeS005G021082TAtanP3 q11EdgeS005G021082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2b6d71f4b8a400c : q11EdgeS005G021082TAtanP4 = N3.frac (152756192876497631099482436143576565196162535537372410927924007805772984015403201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP4_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082TAtanP4 := by
  have hBridge1 : q11EdgeS005G021082TAtanP3 = N3.frac (1374039189173276488849154245669834507152202733129092300592401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c41ad30b4b77e47a
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1374039189173276488849154245669834507152202733129092300592401 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (152756192876497631099482436143576565196162535537372410927924007805772984015403201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP3 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (152756192876497631099482436143576565196162535537372410927924007805772984015403201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP4 = N3.frac (152756192876497631099482436143576565196162535537372410927924007805772984015403201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b6d71f4b8a400c
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152756192876497631099482436143576565196162535537372410927924007805772984015403201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (152756192876497631099482436143576565196162535537372410927924007805772984015403201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP3 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 3 q11EdgeS005G021082TAtanP3 q11EdgeS005G021082TAtanP4 q11EdgeS005G021082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_e0adc038fc0373a7 : q11EdgeS005G021082TAtanP5 = N3.frac (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP5_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082TAtanP5 := by
  have hBridge1 : q11EdgeS005G021082TAtanP4 = N3.frac (152756192876497631099482436143576565196162535537372410927924007805772984015403201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b6d71f4b8a400c
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (152756192876497631099482436143576565196162535537372410927924007805772984015403201 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP4 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP5 = N3.frac (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0adc038fc0373a7
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP4 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 4 q11EdgeS005G021082TAtanP4 q11EdgeS005G021082TAtanP5 q11EdgeS005G021082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_f987e3f7a7d35856 : q11EdgeS005G021082TAtanP6 = N3.frac (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanP6_exact : (q11EdgeS005G021082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082TAtanP6 := by
  have hBridge1 : q11EdgeS005G021082TAtanP5 = N3.frac (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0adc038fc0373a7
  have hBridge2 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-10543865401 : Int) * (-10543865401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (111173097594404890801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G021082TAtanDown ^ 2) = (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanDown) := pow_two q11EdgeS005G021082TAtanDown
  have hBridge9 : (q11EdgeS005G021082TAtanDown ^ 2) = N3.frac (111173097594404890801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (16982379138808608308424046016209182433019885384069899245553085500502726053340631739955155192390854001 : Int) * (111173097594404890801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G021082TAtanP5 * (q11EdgeS005G021082TAtanDown ^ 2)) = N3.frac (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G021082TAtanP6 = N3.frac (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f987e3f7a7d35856
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082TAtanP5 * (q11EdgeS005G021082TAtanDown ^ 2)) = q11EdgeS005G021082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082TAtanDown ^ 2) 5 q11EdgeS005G021082TAtanP5 q11EdgeS005G021082TAtanP6 q11EdgeS005G021082TAtanP5_exact hBridge19
def q11EdgeS005G021082TAtanSeries : QI := ⟨((-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529 : Rat) / (45045 * 2 ^ 520)), ((-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G021082TAtanShifted : QI := ⟨((6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082TAtanPositive : QI := ⟨((3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082TAtanValue : QI := ⟨((9592706493 : Rat) / 8589934592), ((613933215553 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bce7ba02ca6f6b59 : q11EdgeS005G021082TAtanSeries.lo = N3.frac (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_b54711cf4447af00 : q11EdgeS005G021082TAtanSeries.hi = N3.frac (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G021082TAtanSeries_exact : atser q11EdgeS005G021082TAtanRatio = q11EdgeS005G021082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G021082TAtanRatio q11EdgeS005G021082TAtanDown q11EdgeS005G021082TAtanUp q11EdgeS005G021082TAtanH0 q11EdgeS005G021082TAtanP6 q11EdgeS005G021082TAtanSeries
    q11EdgeS005G021082TAtanDown_exact q11EdgeS005G021082TAtanUp_exact q11EdgeS005G021082TAtanH0_exact q11EdgeS005G021082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G021082TAtanSeries.lo = N3.frac (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce7ba02ca6f6b59
      have hBridge3 : q11EdgeS005G021082TAtanSeries.hi = N3.frac (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54711cf4447af00
      have hBridge4 : q11EdgeS005G021082TAtanDown = N3.frac (-10543865401) (1099511627776) := by simp only [q11EdgeS005G021082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G021082TAtanUp = N3.frac (-1317983175) (137438953472) := by simp only [q11EdgeS005G021082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G021082TAtanH0 = N3.frac (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_48ad091d19cbd8cd
      have hBridge7 : q11EdgeS005G021082TAtanP6 = N3.frac (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f987e3f7a7d35856
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-10543865401 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G021082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G021082TAtanDown) = N3.frac (10543865401) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10543865401) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt16 : (-10543865401 : Int) * (8947221571442411832363416341882332201063497474241990688110312890802985696381413980983745830399940482981317446693916995710453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-94338299962212495783249637625331109707981586422711014317730510160621891991573881773552189604531946450965942355593653248237310800736653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) = N3.frac (-94338299962212495783249637625331109707981586422711014317730510160621891991573881773552189604531946450965942355593653248237310800736653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (10543865401 : Int) * (1887983693383955093452143627700063411584233880804757631985704399000737184067404536806069154498120724536104815575538944801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) = N3.frac (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt36 : ((-94338299962212495783249637625331109707981586422711014317730510160621891991573881773552189604531946450965942355593653248237310800736653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) - (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt41 : ((-94338299962212495783249637625331109707981586422711014317730510160621891991573881773552189604531946450965942355593653248237310800736653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19906645942323276718387778845389323810909026212909242032084759539237371768582475147499943604926058626957287340256410982015312730201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1482624085837290265554846851971091490210505351393620842314446251501945775896606228489330726657652018447382524905364359325858840951427565024654062937104562549599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) + (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1482624085837290265554846851971091490210505351393620842314446251501945775896606228489330726657652018447382524905364359325858840951427565024654062937104562549599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-1317983175 : Int) * 1099511627776 - (-10543865401 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G021082TAtanUp - q11EdgeS005G021082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt51 : ((-1482624085837290265554846851971091490210505351393620842314446251501945775896606228489330726657652018447382524905364359325858840951427565024654062937104562549599 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) + (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G021082TAtanUp - q11EdgeS005G021082TAtanDown)) = N3.frac (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt55 : (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) - (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G021082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt59 : (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G021082TAtanDown * q11EdgeS005G021082TAtanH0) + (((-q11EdgeS005G021082TAtanDown) * q11EdgeS005G021082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G021082TAtanUp - q11EdgeS005G021082TAtanDown)) = q11EdgeS005G021082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_caa98170efc5b33e : q11EdgeS005G021082TAtanShifted.lo = N3.frac (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_e471e74e7b11721e : q11EdgeS005G021082TAtanShifted.hi = N3.frac (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G021082TAtanShifted_exact : atanS q11EdgeS005G021082TAtanReduced = q11EdgeS005G021082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G021082TAtanReduced q11EdgeS005G021082TAtanRatio q11EdgeS005G021082TAtanIndex q11EdgeS005G021082TAtanSeries q11EdgeS005G021082TAtanShifted
    q11EdgeS005G021082TAtanIndex_exact q11EdgeS005G021082TAtanRatio_exact q11EdgeS005G021082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G021082TAtanShifted.lo = N3.frac (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa98170efc5b33e
      have hBridge3 : q11EdgeS005G021082TAtanShifted.hi = N3.frac (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e471e74e7b11721e
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (463647609000806116214 : Rat) = N3.frac (463647609000806116214) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116214 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (463647609000806116214 : Int) * 1 * (500000000000000000000 : Int) = (231823804500403058107 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((463647609000806116214 : Rat) / ((10 : Rat)^21)) = N3.frac (231823804500403058107) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (463647609000806116215 : Rat) = N3.frac (463647609000806116215) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116215 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (463647609000806116215 : Int) * 1 * (200000000000000000000 : Int) = (92729521800161223243 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((463647609000806116215 : Rat) / ((10 : Rat)^21)) = N3.frac (92729521800161223243) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G021082TAtanSeries.lo = N3.frac (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce7ba02ca6f6b59
      have hBridge23 : q11EdgeS005G021082TAtanSeries.hi = N3.frac (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b54711cf4447af00
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((231823804500403058107 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1482624085837290265554846989924147870510813009820928240862460261101497431357653510836714333572638374723935297079973541463445125765428833001582168303221782842529 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463 : Int) * 500000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G021082TAtanSeries.lo) = N3.frac (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt32 : ((92729521800161223243 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1482624085696671102105862981908507442994472175151175238978102626011495050650281358514194384299332830034887529064469955213495079623102110960180522125482721571679 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G021082TAtanSeries.hi) = N3.frac (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G021082TAtanSeries.lo) = q11EdgeS005G021082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt39 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt40 : (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G021082TAtanSeries.hi) = q11EdgeS005G021082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G021082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_c1295b6356806ec2 : q11EdgeS005G021082TAtanPositive.lo = N3.frac (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7db705d1eb69c18 : q11EdgeS005G021082TAtanPositive.hi = N3.frac (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082TAtanPositive_exact : atanP q11EdgeS005G021082TAtanMagnitude = q11EdgeS005G021082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082TAtanMagnitude q11EdgeS005G021082TAtanReduced q11EdgeS005G021082TAtanShifted q11EdgeS005G021082TAtanPositive q11EdgeS005G021082TAtanReduced_exact q11EdgeS005G021082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G021082TAtanMagnitude = N3.frac (2048885533) (1000000000) := by simp only [q11EdgeS005G021082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082TAtanShifted.lo = N3.frac (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa98170efc5b33e
  have hBridge3 : q11EdgeS005G021082TAtanShifted.hi = N3.frac (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e471e74e7b11721e
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (2048885533 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge15 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge9).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hBridge16 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : 0 < (2 : Int) := by decide +kernel
  have hInt19 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge20 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge16, hBridge15] using N3.le hInt17 hInt18 hInt19
  have hInt21 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge22 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt21
  have hBridge23 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge24 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge23).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1339016875336592071099714348263137315377113990027628190134409325642849901117332997734702027081403387141018033495341980078329014014446201857094505459590327650871964634867282781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082TAtanShifted.hi) = N3.frac (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6695084376669549867026243897333377990305100752348275105886326900541912929430958682637321404631052269994356933307484093538882256283279006791943901222925824256984459008821788463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082TAtanShifted.lo) = N3.frac (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082TAtanPositive.lo = N3.frac (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1295b6356806ec2
  have hBridge46 : q11EdgeS005G021082TAtanPositive.hi = N3.frac (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7db705d1eb69c18
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082TAtanShifted.hi) = q11EdgeS005G021082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082TAtanShifted.lo) = q11EdgeS005G021082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082TAtanValue_exact : atanI q11LiteralS005G021082T = q11EdgeS005G021082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G021082T q11EdgeS005G021082TAtanMagnitude q11EdgeS005G021082TAtanPositive q11EdgeS005G021082TAtanValue q11EdgeS005G021082TAtanMagnitude_exact q11EdgeS005G021082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G021082T = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082TAtanPositive.lo = N3.frac (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1295b6356806ec2
  have hBridge3 : q11EdgeS005G021082TAtanPositive.hi = N3.frac (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7db705d1eb69c18
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (2048885533 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G021082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1227866431104 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 858863480938351147878949163695843903055700451464401217512774386284610650770204253510318373052764183474048010387366275302570659551475769925653519637358784954081172486331826176 rfl
  have hInt11 : (3293257720355507314894879377309942376008772572758757121443147139691673529719607332787019162458574083156317331704228638803716829077500217224326248936132661177825019311561919651 : Int) * 1099511627776 < ((1227866431104 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2090134117715283062815933434176140173176272367815795851332722807233196286410767052984019653123642871703185803343152592669633166870712380676090150867910053445918827513668173823 rfl
  have hBridge12 : (rdn q11EdgeS005G021082TAtanPositive.lo) = N3.frac (1227866431104) 1099511627776 := root129_rdn_cert (1227866431104 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1227866431106 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4294317501965484704916325432033099237368955891047283113626540273346661456104140002247107354058250979610426385799728956379208040770875196211916186930597204605000089241839992831 rfl
  have hInt15 : (16466288601790947063020449670498361321891704126530451053907254746612709151474880399809229716498359364154678343344779177250777804519716060314464966416243823651544052485955944657 : Int) * 1099511627776 ≤ (1227866431106 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10450670491302686348558087557326821143790908205353702230600945694242373229800716530224582776823784296275742682852865383481811091340065556796802165595746987394999910758160007168 rfl
  have hBridge16 : (rup q11EdgeS005G021082TAtanPositive.hi) = N3.frac (1227866431106) 1099511627776 := root129_rup_cert (1227866431106 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G021082TAtanValue.lo = N3.frac (9592706493) (8589934592) := by simp only [q11EdgeS005G021082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G021082TAtanValue.hi = N3.frac (613933215553) (549755813888) := by simp only [q11EdgeS005G021082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1227866431104 : Int) * 8589934592 = (9592706493 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G021082TAtanPositive.lo) = q11EdgeS005G021082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1227866431106 : Int) * 549755813888 = (613933215553 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G021082TAtanPositive.hi) = q11EdgeS005G021082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G021082T : QI := ⟨((9592706493 : Rat) / 4294967296), ((613933215553 : Rat) / 274877906944)⟩
theorem q11EdgeS005G021082T_exact : smul 2 (atanI q11LiteralS005G021082T) = q11EdgeS005G021082T := by
  exact q11TFromAtan082_exact q11LiteralS005G021082T q11EdgeS005G021082TAtanValue q11EdgeS005G021082T q11EdgeS005G021082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G021082TAtanValue.lo = N3.frac (9592706493) (8589934592) := by simp only [q11EdgeS005G021082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G021082TAtanValue.hi = N3.frac (613933215553) (549755813888) := by simp only [q11EdgeS005G021082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G021082T.lo = N3.frac (9592706493) (4294967296) := by simp only [q11EdgeS005G021082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G021082T.hi = N3.frac (613933215553) (274877906944) := by simp only [q11EdgeS005G021082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (9592706493 : Int) * (4294967296 : Int) = (9592706493 : Int) * 1 * 8589934592 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G021082TAtanValue.lo) = N3.frac (9592706493) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (9592706493 : Int) * 4294967296 = (9592706493 : Int) * 4294967296 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G021082TAtanValue.lo) = q11EdgeS005G021082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (613933215553 : Int) * (274877906944 : Int) = (613933215553 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G021082TAtanValue.hi) = N3.frac (613933215553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (613933215553 : Int) * 274877906944 = (613933215553 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G021082TAtanValue.hi) = q11EdgeS005G021082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
