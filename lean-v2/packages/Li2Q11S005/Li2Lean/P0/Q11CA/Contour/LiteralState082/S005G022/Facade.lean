/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.Edges08_08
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

def q11EdgeS005G022082PE : List EV := [q11EdgeS005G022082P00, q11EdgeS005G022082P01, q11EdgeS005G022082P02, q11EdgeS005G022082P03, q11EdgeS005G022082P04, q11EdgeS005G022082P05, q11EdgeS005G022082P06, q11EdgeS005G022082P07, q11EdgeS005G022082P08]
def q11EdgeS005G022082FE : List EV := [q11EdgeS005G022082F00, q11EdgeS005G022082F01, q11EdgeS005G022082F02, q11EdgeS005G022082F03, q11EdgeS005G022082F04]
theorem q11EdgeS005G022082PE_exact : q11PEdges q11EdgeS005G022082X q11EdgeS005G022082Y = q11EdgeS005G022082PE := by
  change [edge (q11EdgeS005G022082X - pinnedEdge 0) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 1) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 2) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 3) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 4) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 5) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 6) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 7) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X - pinnedEdge 8) q11EdgeS005G022082Y] = q11EdgeS005G022082PE
  rw [q11EdgeS005G022082P00_exact, q11EdgeS005G022082P01_exact, q11EdgeS005G022082P02_exact, q11EdgeS005G022082P03_exact, q11EdgeS005G022082P04_exact, q11EdgeS005G022082P05_exact, q11EdgeS005G022082P06_exact, q11EdgeS005G022082P07_exact, q11EdgeS005G022082P08_exact]
  rfl
theorem q11EdgeS005G022082FE_exact : q11FEdges q11EdgeS005G022082X q11EdgeS005G022082Y = q11EdgeS005G022082FE := by
  change [edge (q11EdgeS005G022082X + frequencyEdge 0) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X + frequencyEdge 1) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X + frequencyEdge 2) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X + frequencyEdge 3) q11EdgeS005G022082Y, edge (q11EdgeS005G022082X + frequencyEdge 4) q11EdgeS005G022082Y] = q11EdgeS005G022082FE
  rw [q11EdgeS005G022082F00_exact, q11EdgeS005G022082F01_exact, q11EdgeS005G022082F02_exact, q11EdgeS005G022082F03_exact, q11EdgeS005G022082F04_exact]
  rfl
def q11EdgeS005G022082W : QI := ⟨((-1874449992584254492553422277551047978618175851935797 : Rat) / 725601311515914730450452480000000000000000000000000), ((-312408331890470667406337121658790299314893664789403 : Rat) / 120933551919319121741742080000000000000000000000000)⟩
def q11EdgeS005G022082D : QI := ⟨((2058258036972169148696101282967675060519714003 : Rat) / 743015742992296683981263339520000000000000000), ((2058258040072727252593106358722244981330600787 : Rat) / 743015742992296683981263339520000000000000000)⟩
theorem q11EdgeS005G022082WCore_exact : q11WIcore q11EdgeS005G022082X q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 = q11EdgeS005G022082W := by
  exact q11WICore082_exact q11EdgeS005G022082X q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G022082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G022082X = (Li2Lean.P0.Q11Data.N3.frac (528269537295673309481) (1802050350894318845000)) := by unfold q11EdgeS005G022082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G022082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6751092765) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3375546381) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G022082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12710134499) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12710134503) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G022082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7583956993) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3791978497) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G022082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2720560161) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (43528962579) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G022082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12539054365) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (50156217463) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G022082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (48658299591) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (48658299595) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G022082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19015078743) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (19015078745) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G022082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4431466353) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (2215733189) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G022082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6229073647) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-6229073645) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G022082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-391629703) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (-25064300517) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G022082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (227474468667) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (454948937339) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G022082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1435189023941) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (717594511973) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G022082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1389513573929) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (347378393483) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G022082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4400806677459) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4400806677651) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G022082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-20028661745) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-40057323487) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G022082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-391440252875) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-195720126435) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G022082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-294694450437) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-147347225179) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G022082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((-6751092765 : Int) * (549755813888) - (-6229073645) * (1099511627776)) * (1099511627776) = (5707054525) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-6751092765) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-6229073645) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5707054525) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((-3375546381 : Int) * (549755813888) - (-6229073647) * (549755813888)) * (274877906944) = (1426763633) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-3375546381) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-6229073647) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1426763633) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5707054525) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1426763633) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-20028661745 : Int) * (549755813888) - (-195720126435) * (549755813888)) * (274877906944) = (87845732345) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-20028661745) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-195720126435) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (87845732345) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-40057323487 : Int) * (1099511627776) - (-391440252875) * (1099511627776)) * (274877906944) = (87845732347) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-40057323487) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-391440252875) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (87845732347) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (87845732345) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (87845732347) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((5707054525 : Int) * (274877906944) + (87845732345) * (1099511627776)) * (1099511627776) = (357089983905) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (5707054525) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (87845732345) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (357089983905) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((1426763633 : Int) * (274877906944) + (87845732347) * (274877906944)) * (68719476736) = (22318123995) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (1426763633) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (87845732347) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (22318123995) (68719476736)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (357089983905) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (22318123995) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((528269537295673309481 : Int) * (1257187716482548928405104471)) * (944793374369680638607360000000000000000000000000) = (664133973280040243759667061375847292994119789551) * (1802050350894318845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (528269537295673309481) (1802050350894318845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (664133973280040243759667061375847292994119789551) (944793374369680638607360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (118099171796210079825920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((528269537295673309481 : Int) * (157148464642155793327314923)) * (118099171796210079825920000000000000000000000000) = (83016746703237118243492459625884910958928684963) * (1802050350894318845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (528269537295673309481) (1802050350894318845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (83016746703237118243492459625884910958928684963) (118099171796210079825920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (1802050350894318845000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (1802050350894318845000) ≤ (528269537295673309481) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (528269537295673309481) (1802050350894318845000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (664133973280040243759667061375847292994119789551) (944793374369680638607360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (83016746703237118243492459625884910958928684963) (118099171796210079825920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-391629703 : Int) * (1099511627776) - (-40057323487) * (17179869184)) * (1099511627776) = (14993022495) * (17179869184) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-391629703) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (-40057323487) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14993022495) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-25064300517 : Int) * (549755813888) - (-20028661745) * (1099511627776)) * (1099511627776) = (14993022973) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-25064300517) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-20028661745) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14993022973) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14993022495) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14993022973) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((664133973280040243759667061375847292994119789551 : Int) * (1099511627776) + (14993022495) * (944793374369680638607360000000000000000000000000)) * (944793374369680638607360000000000000000000000000) = (677017246141559659524851186453571749781229164551) * (944793374369680638607360000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (664133973280040243759667061375847292994119789551) (944793374369680638607360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14993022495) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (677017246141559659524851186453571749781229164551) (944793374369680638607360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (118099171796210079825920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (29524792949052519956480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((83016746703237118243492459625884910958928684963 : Int) * (1099511627776) + (14993022973) * (118099171796210079825920000000000000000000000000)) * (29524792949052519956480000000000000000000000000) = (21156788965567324541909775371845816706101800147) * (118099171796210079825920000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (83016746703237118243492459625884910958928684963) (118099171796210079825920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14993022973) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (21156788965567324541909775371845816706101800147) (29524792949052519956480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (677017246141559659524851186453571749781229164551) (944793374369680638607360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (21156788965567324541909775371845816706101800147) (29524792949052519956480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((677017246141559659524851186453571749781229164551 : Int) * (2000000000000000000000) + (1693147180559945309417) * (944793374369680638607360000000000000000000000000)) * (944793374369680638607360000000000000000000000000) = (1476854365154430494077457713340207925367983724551) * (944793374369680638607360000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (677017246141559659524851186453571749781229164551) (944793374369680638607360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1476854365154430494077457713340207925367983724551) (944793374369680638607360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (29524792949052519956480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (29524792949052519956480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((21156788965567324541909775371845816706101800147 : Int) * (1000000000000000000000) + (846573590279972654709) * (29524792949052519956480000000000000000000000000)) * (29524792949052519956480000000000000000000000000) = (46151698934719538121693491733527723453166120147) * (29524792949052519956480000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (21156788965567324541909775371845816706101800147) (29524792949052519956480000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (46151698934719538121693491733527723453166120147) (29524792949052519956480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1476854365154430494077457713340207925367983724551) (944793374369680638607360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (46151698934719538121693491733527723453166120147) (29524792949052519956480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((-6751092765 : Int) * (1099511627776) - (12710134503) * (1099511627776)) * (274877906944) = (-4865306817) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-6751092765) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12710134503) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4865306817) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((-3375546381 : Int) * (1099511627776) - (12710134499) * (549755813888)) * (1099511627776) = (-19461227261) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-3375546381) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (12710134499) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19461227261) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4865306817) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-19461227261) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-4865306817)) * (8589934592000000000000) = (-11352382573) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4865306817) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-19461227261)) * (103079215104000000000000) = (-136228590827) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-19461227261) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((12710134499 : Int) * (137438953472) - (3791978497) * (1099511627776)) * (1099511627776) = (-17625693477) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (12710134499) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3791978497) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-17625693477) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((12710134503 : Int) * (274877906944) - (7583956993) * (1099511627776)) * (1099511627776) = (-17625693469) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (12710134503) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (7583956993) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-17625693469) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17625693477) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-17625693469) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-17625693477)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-17625693477) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-17625693469)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-17625693469) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((7583956993 : Int) * (1099511627776) - (43528962579) * (274877906944)) * (1099511627776) = (-13193134607) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (7583956993) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (43528962579) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-13193134607) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((3791978497 : Int) * (68719476736) - (2720560161) * (137438953472)) * (137438953472) = (-1649141825) * (137438953472) * (68719476736) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (3791978497) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2720560161) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-1649141825) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13193134607) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1649141825) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-13193134607)) * (16492674416640000000000) = (-56837425697087397571) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-13193134607) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-56837425697087397571) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (82463372083200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-1649141825)) * (82463372083200000000) = (-284187128334653269) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1649141825) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-284187128334653269) (82463372083200000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-56837425697087397571) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-284187128334653269) (82463372083200000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((2720560161 : Int) * (1099511627776) - (50156217463) * (68719476736)) * (1099511627776) = (-6627254887) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (2720560161) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (50156217463) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-6627254887) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((43528962579 : Int) * (274877906944) - (12539054365) * (1099511627776)) * (1099511627776) = (-6627254881) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (43528962579) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12539054365) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-6627254881) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6627254887) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-6627254881) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-6627254887)) * (412316860416000000000000) = (-1371438390618865693223) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6627254887) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1371438390618865693223) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-6627254881)) * (412316860416000000000000) = (-1371438389377230886049) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6627254881) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1371438389377230886049) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1371438390618865693223) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1371438389377230886049) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((12539054365 : Int) * (1099511627776) - (48658299595) * (274877906944)) * (1099511627776) = (1497917865) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (12539054365) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (48658299595) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1497917865) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((50156217463 : Int) * (1099511627776) - (48658299591) * (1099511627776)) * (68719476736) = (93619867) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (50156217463) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (48658299591) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (93619867) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1497917865) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (93619867) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (1497917865)) * (549755813888000000000) = (520984205509669867) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1497917865) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (520984205509669867) (549755813888000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (93619867)) * (515396075520000000000) = (488422694947789679) * (7500000000) * (68719476736) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (93619867) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (488422694947789679) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (520984205509669867) (549755813888000000000)), (Li2Lean.P0.Q11Data.N3.frac (488422694947789679) (515396075520000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((48658299591 : Int) * (549755813888) - (19015078745) * (1099511627776)) * (1099511627776) = (10628142101) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (48658299591) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (19015078745) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10628142101) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((48658299595 : Int) * (549755813888) - (19015078743) * (1099511627776)) * (1099511627776) = (10628142109) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (48658299595) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (19015078743) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10628142109) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10628142101) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10628142109) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10628142101)) * (103079215104000000000000) = (854658874880970256631) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10628142101) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (854658874880970256631) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10628142109)) * (103079215104000000000000) = (854658875524287868879) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10628142109) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (854658875524287868879) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (854658874880970256631) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (854658875524287868879) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((19015078743 : Int) * (137438953472) - (2215733189) * (549755813888)) * (549755813888) = (10152145987) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (19015078743) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2215733189) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (10152145987) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((19015078745 : Int) * (274877906944) - (4431466353) * (549755813888)) * (549755813888) = (10152146039) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (19015078745) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (4431466353) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10152146039) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10152145987) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (10152146039) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (10152145987)) * (51539607552000000000000) = (951763686271097854013) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10152145987) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (951763686271097854013) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (10152146039)) * (51539607552000000000000) = (951763691146097853961) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10152146039) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (951763691146097853961) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (951763686271097854013) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (951763691146097853961) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((4431466353 : Int) * (549755813888) - (-6229073645) * (274877906944)) * (549755813888) = (15092006351) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (4431466353) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-6229073645) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15092006351) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((2215733189 : Int) * (549755813888) - (-6229073647) * (137438953472)) * (549755813888) = (15092006403) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (2215733189) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-6229073647) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15092006403) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15092006351) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (15092006403) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (15092006351)) * (51539607552000000000000) = (1414875595391157993649) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (15092006351) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1414875595391157993649) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (15092006403)) * (17179869184000000000000) = (471625200088719331199) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (15092006403) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (471625200088719331199) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1414875595391157993649) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (471625200088719331199) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((227474468667 : Int) * (1099511627776) - (-25064300517) * (549755813888)) * (1099511627776) = (480013237851) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (227474468667) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-25064300517) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (480013237851) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((454948937339 : Int) * (17179869184) - (-391629703) * (1099511627776)) * (1099511627776) = (480013238331) * (1099511627776) * (17179869184) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (454948937339) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-391629703) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (480013238331) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (480013237851) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (480013238331) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (480013237851)) * (68719476736000000000000) = (23346106367715109760047) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (480013237851) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (480013238331)) * (68719476736000000000000) = (23346106391060572286607) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (480013238331) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1435189023941 : Int) * (1099511627776) - (454948937339) * (1099511627776)) * (549755813888) = (490120043301) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1435189023941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (454948937339) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (490120043301) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((717594511973 : Int) * (549755813888) - (227474468667) * (549755813888)) * (274877906944) = (245060021653) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (717594511973) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (227474468667) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (245060021653) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (490120043301) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (245060021653) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (490120043301)) * (54975581388800000000000) = (10653227627455198041627) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (490120043301) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10653227627455198041627) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (245060021653)) * (82463372083200000000000) = (15979841441345816731393) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (245060021653) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (15979841441345816731393) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10653227627455198041627) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (15979841441345816731393) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1389513573929 : Int) * (549755813888) - (717594511973) * (549755813888)) * (137438953472) = (167979765489) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1389513573929) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (717594511973) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (167979765489) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((347378393483 : Int) * (1099511627776) - (1435189023941) * (137438953472)) * (1099511627776) = (1343838123923) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (347378393483) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (1435189023941) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1343838123923) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (167979765489) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (1343838123923) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (167979765489)) * (68719476736000000000000) = (374456896613319915021) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (167979765489) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (374456896613319915021) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1343838123923)) * (549755813888000000000000) = (2995655172931080284647) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1343838123923) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2995655172931080284647) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (374456896613319915021) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2995655172931080284647) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((4400806677459 : Int) * (137438953472) - (347378393483) * (1099511627776)) * (1099511627776) = (1621779529595) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (4400806677459) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (347378393483) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1621779529595) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((4400806677651 : Int) * (549755813888) - (1389513573929) * (1099511627776)) * (1099511627776) = (1621779529793) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (4400806677651) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1389513573929) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1621779529793) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1621779529595) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1621779529793) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1621779529595)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1621779529595) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1621779529793)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1621779529793) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (29524792949052519956480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (118099171796210079825920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((357089983905 : Int) * (29524792949052519956480000000000000000000000000) - (46151698934719538121693491733527723453166120147) * (1099511627776)) * (118099171796210079825920000000000000000000000000) = (-146251556657683041288528191846933140364178152463) * (1099511627776) * (29524792949052519956480000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (357089983905) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (46151698934719538121693491733527723453166120147) (29524792949052519956480000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-146251556657683041288528191846933140364178152463) (118099171796210079825920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((22318123995 : Int) * (944793374369680638607360000000000000000000000000) - (1476854365154430494077457713340207925367983724551) * (68719476736)) * (944793374369680638607360000000000000000000000000) = (-1170012452491980335967600644133970132399233724551) * (68719476736) * (944793374369680638607360000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (22318123995) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (1476854365154430494077457713340207925367983724551) (944793374369680638607360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1170012452491980335967600644133970132399233724551) (944793374369680638607360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-146251556657683041288528191846933140364178152463) (118099171796210079825920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1170012452491980335967600644133970132399233724551) (944793374369680638607360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (8589934592000000000000) + (-11352382573) * (1)) * (8589934592000000000000) = (-11352382573) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (-136228590827) * (1)) * (103079215104000000000000) = (-136228590827) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-11352382573 : Int) * (1) + (0) * (8589934592000000000000)) * (8589934592000000000000) = (-11352382573) * (8589934592000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-136228590827 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-136228590827) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-11352382573 : Int) * (16492674416640000000000) + (-56837425697087397571) * (8589934592000000000000)) * (412316860416000000000000) = (-1420935642972099302779) * (8589934592000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-11352382573) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-56837425697087397571) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1420935642972099302779) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (82463372083200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-136228590827 : Int) * (82463372083200000000) + (-284187128334653269) * (103079215104000000000000)) * (103079215104000000000000) = (-355233910554545177077) * (103079215104000000000000) * (82463372083200000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-136228590827) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-284187128334653269) (82463372083200000000)) = (Li2Lean.P0.Q11Data.N3.frac (-355233910554545177077) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1420935642972099302779) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-355233910554545177077) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-1420935642972099302779 : Int) * (412316860416000000000000) + (-1371438390618865693223) * (412316860416000000000000)) * (68719476736000000000000) = (-465395672265160832667) * (412316860416000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-1420935642972099302779) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1371438390618865693223) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-465395672265160832667) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-355233910554545177077 : Int) * (412316860416000000000000) + (-1371438389377230886049) * (103079215104000000000000)) * (137438953472000000000000) = (-930791343865137198119) * (103079215104000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-355233910554545177077) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1371438389377230886049) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-930791343865137198119) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-465395672265160832667) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-930791343865137198119) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-465395672265160832667 : Int) * (549755813888000000000) + (520984205509669867) * (68719476736000000000000)) * (17179869184000000000000) = (-100068161644113024823) * (68719476736000000000000) * (549755813888000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-465395672265160832667) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (520984205509669867) (549755813888000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-100068161644113024823) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-930791343865137198119 : Int) * (515396075520000000000) + (488422694947789679) * (137438953472000000000000)) * (412316860416000000000000) = (-2401635875637179851157) * (137438953472000000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-930791343865137198119) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (488422694947789679) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2401635875637179851157) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-100068161644113024823) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2401635875637179851157) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-100068161644113024823 : Int) * (103079215104000000000000) + (854658874880970256631) * (17179869184000000000000)) * (103079215104000000000000) = (254249905016292107693) * (17179869184000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-100068161644113024823) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (854658874880970256631) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (254249905016292107693) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2401635875637179851157 : Int) * (103079215104000000000000) + (854658875524287868879) * (412316860416000000000000)) * (412316860416000000000000) = (1016999626459971624359) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2401635875637179851157) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (854658875524287868879) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1016999626459971624359) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (254249905016292107693) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1016999626459971624359) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((254249905016292107693 : Int) * (51539607552000000000000) + (951763686271097854013) * (103079215104000000000000)) * (34359738368000000000000) = (719259092519495938573) * (103079215104000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (254249905016292107693) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (951763686271097854013) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (719259092519495938573) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((1016999626459971624359 : Int) * (51539607552000000000000) + (951763691146097853961) * (412316860416000000000000)) * (412316860416000000000000) = (8631109155628754456047) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1016999626459971624359) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (951763691146097853961) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8631109155628754456047) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (719259092519495938573) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8631109155628754456047) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((719259092519495938573 : Int) * (51539607552000000000000) + (1414875595391157993649) * (34359738368000000000000)) * (103079215104000000000000) = (4987528468340803803017) * (34359738368000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (719259092519495938573) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1414875595391157993649) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((8631109155628754456047 : Int) * (17179869184000000000000) + (471625200088719331199) * (412316860416000000000000)) * (412316860416000000000000) = (19950113957758018404823) * (412316860416000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (8631109155628754456047) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (471625200088719331199) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (4987528468340803803017)) * (51539607552000000000000) = (4987528468340803803017) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (19950113957758018404823)) * (206158430208000000000000) = (19950113957758018404823) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (118099171796210079825920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (90700163939489341306306560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-146251556657683041288528191846933140364178152463 : Int) * (206158430208000000000000) - (19950113957758018404823) * (118099171796210079825920000000000000000000000000)) * (90700163939489341306306560000000000000000000000000) = (-121098321943266465639774773078517905654531350388459) * (118099171796210079825920000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-146251556657683041288528191846933140364178152463) (118099171796210079825920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (19950113957758018404823) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-121098321943266465639774773078517905654531350388459) (90700163939489341306306560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (944793374369680638607360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (22675040984872335326576640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1170012452491980335967600644133970132399233724551 : Int) * (51539607552000000000000) - (4987528468340803803017) * (944793374369680638607360000000000000000000000000)) * (22675040984872335326576640000000000000000000000000) = (-30274580458066549086591380944917375695981267592349) * (944793374369680638607360000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1170012452491980335967600644133970132399233724551) (944793374369680638607360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4987528468340803803017) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-30274580458066549086591380944917375695981267592349) (22675040984872335326576640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-121098321943266465639774773078517905654531350388459) (90700163939489341306306560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-30274580458066549086591380944917375695981267592349) (22675040984872335326576640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (68719476736000000000000) + (23346106367715109760047) * (1)) * (68719476736000000000000) = (23346106367715109760047) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (23346106391060572286607) * (1)) * (68719476736000000000000) = (23346106391060572286607) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((23346106367715109760047 : Int) * (54975581388800000000000) + (10653227627455198041627) * (68719476736000000000000)) * (274877906944000000000000) = (146650563608136429248323) * (68719476736000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (23346106367715109760047) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10653227627455198041627) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (146650563608136429248323) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((23346106391060572286607 : Int) * (82463372083200000000000) + (15979841441345816731393) * (68719476736000000000000)) * (412316860416000000000000) = (219975845553092517376607) * (68719476736000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (23346106391060572286607) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15979841441345816731393) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (219975845553092517376607) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146650563608136429248323) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (219975845553092517376607) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((146650563608136429248323 : Int) * (68719476736000000000000) + (374456896613319915021) * (274877906944000000000000)) * (274877906944000000000000) = (148148391194589708908407) * (274877906944000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (146650563608136429248323) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (374456896613319915021) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((219975845553092517376607 : Int) * (549755813888000000000000) + (2995655172931080284647) * (412316860416000000000000)) * (1649267441664000000000000) = (888890347731163310360369) * (412316860416000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (219975845553092517376607) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2995655172931080284647) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((148148391194589708908407 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (148148391194589708908407) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((888890347731163310360369 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (888890347731163310360369) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (90700163939489341306306560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (725601311515914730450452480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-121098321943266465639774773078517905654531350388459 : Int) * (1649267441664000000000000) - (888890347731163310360369) * (90700163939489341306306560000000000000000000000000)) * (725601311515914730450452480000000000000000000000000) = (-1359857171990349483530464767832980095298214914435797) * (90700163939489341306306560000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-121098321943266465639774773078517905654531350388459) (90700163939489341306306560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (888890347731163310360369) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1359857171990349483530464767832980095298214914435797) (725601311515914730450452480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (22675040984872335326576640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (362800655757957365225226240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-30274580458066549086591380944917375695981267592349 : Int) * (274877906944000000000000) - (148148391194589708908407) * (22675040984872335326576640000000000000000000000000)) * (362800655757957365225226240000000000000000000000000) = (-679928585427189200287717899082766945972063806868209) * (22675040984872335326576640000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-30274580458066549086591380944917375695981267592349) (22675040984872335326576640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (148148391194589708908407) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-679928585427189200287717899082766945972063806868209) (362800655757957365225226240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1359857171990349483530464767832980095298214914435797) (725601311515914730450452480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-679928585427189200287717899082766945972063806868209) (362800655757957365225226240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-147347225179) * (51539607552000000000000)) * (51539607552000000000000) = (18275815930956708314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-147347225179) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-294694450437) * (103079215104000000000000)) * (103079215104000000000000) = (36551631869404219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-294694450437) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G022082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (18275815930956708314171)) * (25769803776000000000000) = (18275815930956708314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (36551631869404219454039)) * (51539607552000000000000) = (36551631869404219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G022082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (725601311515914730450452480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (725601311515914730450452480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-1359857171990349483530464767832980095298214914435797 : Int) * (51539607552000000000000) - (36551631869404219454039) * (725601311515914730450452480000000000000000000000000)) * (725601311515914730450452480000000000000000000000000) = (-1874449992584254492553422277551047978618175851935797) * (725601311515914730450452480000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-1359857171990349483530464767832980095298214914435797) (725601311515914730450452480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (36551631869404219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1874449992584254492553422277551047978618175851935797) (725601311515914730450452480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (362800655757957365225226240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (120933551919319121741742080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-679928585427189200287717899082766945972063806868209 : Int) * (25769803776000000000000) - (18275815930956708314171) * (362800655757957365225226240000000000000000000000000)) * (120933551919319121741742080000000000000000000000000) = (-312408331890470667406337121658790299314893664789403) * (362800655757957365225226240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-679928585427189200287717899082766945972063806868209) (362800655757957365225226240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18275815930956708314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-312408331890470667406337121658790299314893664789403) (120933551919319121741742080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G022082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1874449992584254492553422277551047978618175851935797) (725601311515914730450452480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-312408331890470667406337121658790299314893664789403) (120933551919319121741742080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G022082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1874449992584254492553422277551047978618175851935797) (725601311515914730450452480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-312408331890470667406337121658790299314893664789403) (120933551919319121741742080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G022082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G022082FS48.v))) q11EdgeS005G022082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082E0.g q11EdgeS005G022082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G022082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F00.g q11EdgeS005G022082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P00.g q11EdgeS005G022082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P01.g q11EdgeS005G022082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P02.g q11EdgeS005G022082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P03.g q11EdgeS005G022082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P04.g q11EdgeS005G022082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P05.g q11EdgeS005G022082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P06.g q11EdgeS005G022082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082P07.g q11EdgeS005G022082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F01.g q11EdgeS005G022082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F02.g q11EdgeS005G022082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F03.g q11EdgeS005G022082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G022082F04.g q11EdgeS005G022082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G022082FS48.v))) = q11EdgeS005G022082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G022082DCore_exact : q11DIcore q11EdgeS005G022082Xp q11EdgeS005G022082Yp q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 = q11EdgeS005G022082D := by
  refine q11DICore082_exact q11EdgeS005G022082Xp q11EdgeS005G022082Yp q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 q11EdgeGlobals082L11 q11EdgeS005G022082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G022082Xp = N3.frac (-348855348001050000) (360410070178863769) := by simp only [q11EdgeS005G022082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G022082Yp = N3.frac (-53908906070959803101) (72082014035772753800) := by simp only [q11EdgeS005G022082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082FS48.c0 = N3.frac (-491889287812572018894205500527659736985270639780604001749449639662322768707698372176631390320973108000480925119954442494482844377920002045902168885363116574701946076109572520360576587105299439543361213967971566813182666274104451616280916610621580669618737406528433588664063303655594221049623968745518387550796958271605910993048534723108910048314142078734835036313130520332726203359883926014112007499532380708952012707058024865257797079790964445729252933594115299834289932682840318358773020203613341627038146111457432420604987043511982011211827979509356630976675473075797018686457927178692594880886207651494142345756625575488072794759106111033030920635072121991433115472272202646965323955584712426859700836971627269450663404382416872017805578383684321714678221492750350001610111492441071071074885646857430890726605628828255065385381895189477759) (532417128110385887106677809022536119326169507396120300093239230091708893814031554695782483820994161921725336003600848862499081066437069107689532375137300915785261933358916176052802729052258002231630043246205821044413470099351788205031275806031998370246337827550538183663461570121343794069129082644856172973332038999025723031450579802843731122631281592532313871315229079454526534217564303032490923128354048965378919018281597459305768989633326889058208258647492300340101293656328067942059526901454269434451113414091708201109823429740659301023910849752309453544254909346714923818044403748431420307291840207681708061521070855813435344944049488081595785288695006268451989821523994670070560207829240610627748115329960131466477528910159034845857716248815495984960949010104560896625846805424460919521451548138600958177058560041364166614618104810522241) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082FS48.c1 = N3.frac (60191917278101156721781147780903769514092903099685144542506159610943244698020902172044973888104892876402798246908357640502166971945395704217953944307537342553355856128844260454964645967649049378848278142438790176642108745480143012938769489710498765470768738691470679761020806024393154971361132511732080463888563393272874861307037185753026683927825349458685810616717910815397989655245714564333832943605150973287139255232192788489703099752551802731153717044115023584082558961106002799467362114250016504147524134409349904946718374518723438327796206117904256346011105037753172496698588571281208465135784310340737440973407945489472462125719855744539054157982612296480889706230606251406929263765176711786524034470500605845468713253263069363495583271614716098396000830266747325859474016817504218623308739267673484314977766571185123394481341337725357787586091116413671) (191888494506693279513109314429567772334306121233813653510768810296186728951998948008514262656515676828204899998147378770988159581236207126276695483505317525133809892654725858188125532277787179374134604340027827745673899969193594597939361760682937708405764696775254837594782338438204389333081735867032672710622171869807695753386443817638851573740625449570714942563344617906664330263846825706102283119304157741422319744261425788775840777869830583347489847959716794818654246291078254135109058967324856952620388409338156130672466180499184102096099796159031586520237445290749021345812809860723722846952645313864735662664066509860022745798605628717459888248398339109113962355868699120747176520067683051236950726213179487969605716581767109434605526085208175491020175977472698157836305057012824682151819443825054041289615849785167325567777364920262222337413908883586329) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G022082FS48.s0 = N3.frac (203747213086588613348323158292974397731647018521238115055346279804998245196914951378674934952317999707204152609058513993577941713835375453913902285682393935932910329413467004274552123309558422377969959440804410273638132690458492411837657557064623099280654834694965768054591283593911439755130575008993333509523493196638547111057053889228097649315408174178186447122313456181096120019868103002887325760763260097380603142027432168697743595967012923950179698281418023969986544971011743082607328061494074730027094273339911772401851753802734553682153584501525848898680211037567250982496843947790381732595745598533829686825512365444644876224275847173381501002596541119431767126656112718850931908313930381786843458395314437010895926200104027165000382230480060663481999531508514969674666093703147322361121968568788872600262955474236930401683768000000000) (532417128110385887106677809022536119326169507396120300093239230091708893814031554695782483820994161921725336003600848862499081066437069107689532375137300915785261933358916176052802729052258002231630043246205821044413470099351788205031275806031998370246337827550538183663461570121343794069129082644856172973332038999025723031450579802843731122631281592532313871315229079454526534217564303032490923128354048965378919018281597459305768989633326889058208258647492300340101293656328067942059526901454269434451113414091708201109823429740659301023910849752309453544254909346714923818044403748431420307291840207681708061521070855813435344944049488081595785288695006268451989821523994670070560207829240610627748115329960131466477528910159034845857716248815495984960949010104560896625846805424460919521451548138600958177058560041364166614618104810522241) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G022082FS48.s1 = N3.frac (-182203532947172800820463307065350569854472756078677820408477344563760403472748006710091512389826525698455986987543316418794262732549332400139418443076922046680788801974938869734432905872472184516930163181005743822618481666408896245681027523421147503821682880906213028610008574904487564394850864193544483575808038102255746025566051544793552519019911186473114997990166582605968454336123903005090807538767812563936054306092182074823079616196396458583874495613858489204170790041367011354163495880240719683458466957665470208457424505899742021067440408007082694472363833277101884305252089585500349677386513045409881183119022280423299325508849674981964813411683151545473662227320884851819208292434940106285174251026159214663270893301417678133211071738682399369200203448897057304026141858871166460248075843027907915543029125921519402603532194582408344413322458500000000) (191888494506693279513109314429567772334306121233813653510768810296186728951998948008514262656515676828204899998147378770988159581236207126276695483505317525133809892654725858188125532277787179374134604340027827745673899969193594597939361760682937708405764696775254837594782338438204389333081735867032672710622171869807695753386443817638851573740625449570714942563344617906664330263846825706102283119304157741422319744261425788775840777869830583347489847959716794818654246291078254135109058967324856952620388409338156130672466180499184102096099796159031586520237445290749021345812809860723722846952645313864735662664066509860022745798605628717459888248398339109113962355868699120747176520067683051236950726213179487969605716581767109434605526085208175491020175977472698157836305057012824682151819443825054041289615849785167325567777364920262222337413908883586329) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G022082FS48.v.lo = N3.frac (-294694450437) (1099511627776) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G022082FS48.v.hi = N3.frac (-147347225179) (549755813888) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G022082FS48.d.lo = N3.frac (17183460807) (137438953472) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G022082FS48.d.hi = N3.frac (137467687307) (1099511627776) := by simp only [q11LiteralS005G022082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G022082P00.g.lo = N3.frac (-6751092765) (1099511627776) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G022082P00.g.hi = N3.frac (-3375546381) (549755813888) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G022082P00.l.lo = N3.frac (-38888252513) (274877906944) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G022082P00.l.hi = N3.frac (-311106020065) (2199023255552) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G022082P00.a.lo = N3.frac (27337750765) (549755813888) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G022082P00.a.hi = N3.frac (13668875383) (274877906944) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G022082PE.getD 0 dflt).g.lo = q11EdgeS005G022082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G022082PE.getD 0 dflt).g.lo = N3.frac (-6751092765) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G022082PE.getD 0 dflt).g.hi = q11EdgeS005G022082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G022082PE.getD 0 dflt).g.hi = N3.frac (-3375546381) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G022082PE.getD 0 dflt).l.lo = q11EdgeS005G022082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G022082PE.getD 0 dflt).l.lo = N3.frac (-38888252513) (274877906944) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G022082PE.getD 0 dflt).l.hi = q11EdgeS005G022082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G022082PE.getD 0 dflt).l.hi = N3.frac (-311106020065) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G022082PE.getD 0 dflt).a.lo = q11EdgeS005G022082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G022082PE.getD 0 dflt).a.lo = N3.frac (27337750765) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G022082PE.getD 0 dflt).a.hi = q11EdgeS005G022082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G022082PE.getD 0 dflt).a.hi = N3.frac (13668875383) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-348855348001050000 : Int) * 1 < (0 : Int) * 360410070178863769 := by decide +kernel
  have hBridge38 : q11EdgeS005G022082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-348855348001050000 : Int) * (-311106020065 : Int) * (49534382866153112265417555968 : Int) = (6783187430937326183816765625 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) = N3.frac (6783187430937326183816765625) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-348855348001050000 : Int) * (-38888252513 : Int) * (6191797858269139033177194496 : Int) = (847898428973457636821165625 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge48 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) = N3.frac (847898428973457636821165625) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (72082014035772753800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-53908906070959803101 : Int) * 1 < (0 : Int) * 72082014035772753800 := by decide +kernel
  have hBridge52 : q11EdgeS005G022082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-53908906070959803101 : Int) * (13668875383 : Int) * (19813753146461244906167022387200 : Int) = (-736874119117801703789785962683 : Int) * 72082014035772753800 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi) = N3.frac (-736874119117801703789785962683) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-53908906070959803101 : Int) * (27337750765 : Int) * (7925501258584497962466808954880 : Int) = (-294749647636338900301722424453 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo) = N3.frac (-294749647636338900301722424453) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((6783187430937326183816765625 : Int) * 19813753146461244906167022387200 + (-736874119117801703789785962683 : Int) * 49534382866153112265417555968) * (19813753146461244906167022387200 : Int) = (1976400853257128769736920287317 : Int) * 49534382866153112265417555968 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) = N3.frac (1976400853257128769736920287317) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((847898428973457636821165625 : Int) * 7925501258584497962466808954880 + (-294749647636338900301722424453 : Int) * 6191797858269139033177194496) * (7925501258584497962466808954880 : Int) = (790560341449686874829369575547 : Int) * 6191797858269139033177194496 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) = N3.frac (790560341449686874829369575547) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G022082P01.g.lo = N3.frac (12710134499) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G022082P01.g.hi = N3.frac (12710134503) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G022082P01.l.lo = N3.frac (-38008738499) (274877906944) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G022082P01.l.hi = N3.frac (-152034953981) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G022082P01.a.lo = N3.frac (-103494329477) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G022082P01.a.hi = N3.frac (-103494329475) (1099511627776) := by simp only [q11EdgeS005G022082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G022082PE.getD 1 dflt).g.lo = q11EdgeS005G022082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G022082PE.getD 1 dflt).g.lo = N3.frac (12710134499) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G022082PE.getD 1 dflt).g.hi = q11EdgeS005G022082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G022082PE.getD 1 dflt).g.hi = N3.frac (12710134503) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G022082PE.getD 1 dflt).l.lo = q11EdgeS005G022082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G022082PE.getD 1 dflt).l.lo = N3.frac (-38008738499) (274877906944) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G022082PE.getD 1 dflt).l.hi = q11EdgeS005G022082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G022082PE.getD 1 dflt).l.hi = N3.frac (-152034953981) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G022082PE.getD 1 dflt).a.lo = q11EdgeS005G022082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G022082PE.getD 1 dflt).a.lo = N3.frac (-103494329477) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G022082PE.getD 1 dflt).a.hi = q11EdgeS005G022082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G022082PE.getD 1 dflt).a.hi = N3.frac (-103494329475) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-348855348001050000 : Int) * (-152034953981 : Int) * (24767191433076556132708777984 : Int) = (3314887923710336068105003125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) = N3.frac (3314887923710336068105003125) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-348855348001050000 : Int) * (-38008738499 : Int) * (6191797858269139033177194496 : Int) = (828721981009346989213996875 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge100 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) = N3.frac (828721981009346989213996875) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-53908906070959803101 : Int) * (-103494329475 : Int) * (3170200503433799184986723581952 : Int) = (223170643461789663664640828079 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi) = N3.frac (223170643461789663664640828079) (3170200503433799184986723581952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-53908906070959803101 : Int) * (-103494329477 : Int) * (79255012585844979624668089548800 : Int) = (5579266086652559403757940308177 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo) = N3.frac (5579266086652559403757940308177) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((3314887923710336068105003125 : Int) * 3170200503433799184986723581952 + (223170643461789663664640828079 : Int) * 24767191433076556132708777984) * (3170200503433799184986723581952 : Int) = (647476297696712680382081228079 : Int) * 24767191433076556132708777984 * 3170200503433799184986723581952 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) = N3.frac (647476297696712680382081228079) (3170200503433799184986723581952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((828721981009346989213996875 : Int) * 79255012585844979624668089548800 + (5579266086652559403757940308177 : Int) * 6191797858269139033177194496) * (79255012585844979624668089548800 : Int) = (16186907443572200865697100308177 : Int) * 6191797858269139033177194496 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) = N3.frac (16186907443572200865697100308177) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G022082P02.g.lo = N3.frac (7583956993) (274877906944) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G022082P02.g.hi = N3.frac (3791978497) (137438953472) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G022082P02.l.lo = N3.frac (-252957104471) (2199023255552) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G022082P02.l.hi = N3.frac (-126478552233) (1099511627776) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G022082P02.a.lo = N3.frac (-128754448467) (549755813888) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G022082P02.a.hi = N3.frac (-64377224233) (274877906944) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G022082PE.getD 2 dflt).g.lo = q11EdgeS005G022082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G022082PE.getD 2 dflt).g.lo = N3.frac (7583956993) (274877906944) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G022082PE.getD 2 dflt).g.hi = q11EdgeS005G022082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G022082PE.getD 2 dflt).g.hi = N3.frac (3791978497) (137438953472) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G022082PE.getD 2 dflt).l.lo = q11EdgeS005G022082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G022082PE.getD 2 dflt).l.lo = N3.frac (-252957104471) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G022082PE.getD 2 dflt).l.hi = q11EdgeS005G022082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G022082PE.getD 2 dflt).l.hi = N3.frac (-126478552233) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G022082PE.getD 2 dflt).a.lo = q11EdgeS005G022082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G022082PE.getD 2 dflt).a.lo = N3.frac (-128754448467) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G022082PE.getD 2 dflt).a.hi = q11EdgeS005G022082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G022082PE.getD 2 dflt).a.hi = N3.frac (-64377224233) (274877906944) := hBridge137.trans hBridge126
  have hInt139 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-348855348001050000 : Int) * (-126478552233 : Int) * (24767191433076556132708777984 : Int) = (2757669959619512160240290625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) = N3.frac (2757669959619512160240290625) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-348855348001050000 : Int) * (-252957104471 : Int) * (49534382866153112265417555968 : Int) = (5515339919348041616730909375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) = N3.frac (5515339919348041616730909375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-53908906070959803101 : Int) * (-64377224233 : Int) * (19813753146461244906167022387200 : Int) = (3470505734285914253762605746533 : Int) * 72082014035772753800 * 274877906944 := by decide +kernel
  have hBridge153 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi) = N3.frac (3470505734285914253762605746533) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-53908906070959803101 : Int) * (-128754448467 : Int) * (39627506292922489812334044774400 : Int) = (6941011468625737413596171296167 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo) = N3.frac (6941011468625737413596171296167) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((2757669959619512160240290625 : Int) * 19813753146461244906167022387200 + (3470505734285914253762605746533 : Int) * 24767191433076556132708777984) * (19813753146461244906167022387200 : Int) = (5676641701981523981954838246533 : Int) * 24767191433076556132708777984 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) = N3.frac (5676641701981523981954838246533) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((5515339919348041616730909375 : Int) * 39627506292922489812334044774400 + (6941011468625737413596171296167 : Int) * 49534382866153112265417555968) * (39627506292922489812334044774400 : Int) = (11353283404104170706980898796167 : Int) * 49534382866153112265417555968 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) = N3.frac (11353283404104170706980898796167) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G022082P03.g.lo = N3.frac (2720560161) (68719476736) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G022082P03.g.hi = N3.frac (43528962579) (1099511627776) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G022082P03.l.lo = N3.frac (-163505647319) (2199023255552) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G022082P03.l.hi = N3.frac (-163505647317) (2199023255552) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G022082P03.a.lo = N3.frac (-100482406103) (274877906944) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G022082P03.a.hi = N3.frac (-200964812205) (549755813888) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G022082PE.getD 3 dflt).g.lo = q11EdgeS005G022082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G022082PE.getD 3 dflt).g.lo = N3.frac (2720560161) (68719476736) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G022082PE.getD 3 dflt).g.hi = q11EdgeS005G022082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G022082PE.getD 3 dflt).g.hi = N3.frac (43528962579) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G022082PE.getD 3 dflt).l.lo = q11EdgeS005G022082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G022082PE.getD 3 dflt).l.lo = N3.frac (-163505647319) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G022082PE.getD 3 dflt).l.hi = q11EdgeS005G022082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G022082PE.getD 3 dflt).l.hi = N3.frac (-163505647317) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G022082PE.getD 3 dflt).a.lo = q11EdgeS005G022082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G022082PE.getD 3 dflt).a.lo = N3.frac (-100482406103) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G022082PE.getD 3 dflt).a.hi = q11EdgeS005G022082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G022082PE.getD 3 dflt).a.hi = N3.frac (-200964812205) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-348855348001050000 : Int) * (-163505647317 : Int) * (49534382866153112265417555968 : Int) = (3564988718431811390355178125 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) = N3.frac (3564988718431811390355178125) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-348855348001050000 : Int) * (-163505647319 : Int) * (49534382866153112265417555968 : Int) = (3564988718475418308855309375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) = N3.frac (3564988718475418308855309375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-53908906070959803101 : Int) * (-200964812205 : Int) * (7925501258584497962466808954880 : Int) = (2166758636945484246859248329541 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi) = N3.frac (2166758636945484246859248329541) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-53908906070959803101 : Int) * (-100482406103 : Int) * (19813753146461244906167022387200 : Int) = (5416896592390665070183600725403 : Int) * 72082014035772753800 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo) = N3.frac (5416896592390665070183600725403) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((3564988718431811390355178125 : Int) * 7925501258584497962466808954880 + (2166758636945484246859248329541 : Int) * 49534382866153112265417555968) * (7925501258584497962466808954880 : Int) = (2737156831894574069316076829541 : Int) * 49534382866153112265417555968 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) = N3.frac (2737156831894574069316076829541) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((3564988718475418308855309375 : Int) * 19813753146461244906167022387200 + (5416896592390665070183600725403 : Int) * 49534382866153112265417555968) * (19813753146461244906167022387200 : Int) = (6842892079780832393725724475403 : Int) * 49534382866153112265417555968 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) = N3.frac (6842892079780832393725724475403) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G022082P04.g.lo = N3.frac (12539054365) (274877906944) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G022082P04.g.hi = N3.frac (50156217463) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G022082P04.l.lo = N3.frac (-44416085831) (2199023255552) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G022082P04.l.hi = N3.frac (-44416085829) (2199023255552) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G022082P04.a.lo = N3.frac (-533218178065) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G022082P04.a.hi = N3.frac (-533218178063) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G022082PE.getD 4 dflt).g.lo = q11EdgeS005G022082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G022082PE.getD 4 dflt).g.lo = N3.frac (12539054365) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G022082PE.getD 4 dflt).g.hi = q11EdgeS005G022082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G022082PE.getD 4 dflt).g.hi = N3.frac (50156217463) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G022082PE.getD 4 dflt).l.lo = q11EdgeS005G022082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G022082PE.getD 4 dflt).l.lo = N3.frac (-44416085831) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G022082PE.getD 4 dflt).l.hi = q11EdgeS005G022082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G022082PE.getD 4 dflt).l.hi = N3.frac (-44416085829) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G022082PE.getD 4 dflt).a.lo = q11EdgeS005G022082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G022082PE.getD 4 dflt).a.lo = N3.frac (-533218178065) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G022082PE.getD 4 dflt).a.hi = q11EdgeS005G022082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G022082PE.getD 4 dflt).a.hi = N3.frac (-533218178063) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-348855348001050000 : Int) * (-44416085829 : Int) * (49534382866153112265417555968 : Int) = (968424317420018773882528125 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) = N3.frac (968424317420018773882528125) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-348855348001050000 : Int) * (-44416085831 : Int) * (49534382866153112265417555968 : Int) = (968424317463625692382659375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) = N3.frac (968424317463625692382659375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-53908906070959803101 : Int) * (-533218178063 : Int) * (79255012585844979624668089548800 : Int) = (28745208676526586003224437573363 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi) = N3.frac (28745208676526586003224437573363) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-53908906070959803101 : Int) * (-533218178065 : Int) * (15851002517168995924933617909760 : Int) = (5749041735326880763073271435913 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo) = N3.frac (5749041735326880763073271435913) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((968424317420018773882528125 : Int) * 79255012585844979624668089548800 + (28745208676526586003224437573363 : Int) * 49534382866153112265417555968) * (79255012585844979624668089548800 : Int) = (30294687584398616041436482573363 : Int) * 49534382866153112265417555968 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) = N3.frac (30294687584398616041436482573363) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((968424317463625692382659375 : Int) * 15851002517168995924933617909760 + (5749041735326880763073271435913 : Int) * 49534382866153112265417555968) * (15851002517168995924933617909760 : Int) = (6058937516915240984635722435913 : Int) * 49534382866153112265417555968 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) = N3.frac (6058937516915240984635722435913) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G022082P05.g.lo = N3.frac (48658299591) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G022082P05.g.hi = N3.frac (48658299595) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G022082P05.l.lo = N3.frac (47501034337) (1099511627776) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G022082P05.l.hi = N3.frac (23750517169) (549755813888) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G022082P05.a.lo = N3.frac (-10154488715) (17179869184) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G022082P05.a.hi = N3.frac (-324943638879) (549755813888) := by simp only [q11EdgeS005G022082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G022082PE.getD 5 dflt).g.lo = q11EdgeS005G022082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G022082PE.getD 5 dflt).g.lo = N3.frac (48658299591) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G022082PE.getD 5 dflt).g.hi = q11EdgeS005G022082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G022082PE.getD 5 dflt).g.hi = N3.frac (48658299595) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G022082PE.getD 5 dflt).l.lo = q11EdgeS005G022082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G022082PE.getD 5 dflt).l.lo = N3.frac (47501034337) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G022082PE.getD 5 dflt).l.hi = q11EdgeS005G022082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G022082PE.getD 5 dflt).l.hi = N3.frac (23750517169) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G022082PE.getD 5 dflt).a.lo = q11EdgeS005G022082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G022082PE.getD 5 dflt).a.lo = N3.frac (-10154488715) (17179869184) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G022082PE.getD 5 dflt).a.hi = q11EdgeS005G022082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G022082PE.getD 5 dflt).a.hi = N3.frac (-324943638879) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-348855348001050000 : Int) * (23750517169 : Int) * (12383595716538278066354388992 : Int) = (-517843433262275490939215625 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) = N3.frac (-517843433262275490939215625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-348855348001050000 : Int) * (47501034337 : Int) * (24767191433076556132708777984 : Int) = (-1035686866502747522628365625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) = N3.frac (-1035686866502747522628365625) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-53908906070959803101 : Int) * (-324943638879 : Int) * (39627506292922489812334044774400 : Int) = (17517356106683893007776288363779 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi) = N3.frac (17517356106683893007776288363779) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (247671914330765561327087779840 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-53908906070959803101 : Int) * (-10154488715 : Int) * (247671914330765561327087779840 : Int) = (109483475667111261961545301043 : Int) * 72082014035772753800 * 17179869184 := by decide +kernel
  have hBridge302 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo) = N3.frac (109483475667111261961545301043) (247671914330765561327087779840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-517843433262275490939215625 : Int) * 39627506292922489812334044774400 + (17517356106683893007776288363779 : Int) * 12383595716538278066354388992) * (39627506292922489812334044774400 : Int) = (15860257120244611436770798363779 : Int) * 12383595716538278066354388992 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) = N3.frac (15860257120244611436770798363779) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (247671914330765561327087779840 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (247671914330765561327087779840 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1035686866502747522628365625 : Int) * 247671914330765561327087779840 + (109483475667111261961545301043 : Int) * 24767191433076556132708777984) * (247671914330765561327087779840 : Int) = (99126607002083786735261644793 : Int) * 24767191433076556132708777984 * 247671914330765561327087779840 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) = N3.frac (99126607002083786735261644793) (247671914330765561327087779840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G022082P06.g.lo = N3.frac (19015078743) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G022082P06.g.hi = N3.frac (19015078745) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G022082P06.l.lo = N3.frac (246521946225) (2199023255552) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G022082P06.l.hi = N3.frac (246521946229) (2199023255552) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G022082P06.a.lo = N3.frac (-94006680721) (137438953472) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G022082P06.a.hi = N3.frac (-376026722883) (549755813888) := by simp only [q11EdgeS005G022082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G022082PE.getD 6 dflt).g.lo = q11EdgeS005G022082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G022082PE.getD 6 dflt).g.lo = N3.frac (19015078743) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G022082PE.getD 6 dflt).g.hi = q11EdgeS005G022082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G022082PE.getD 6 dflt).g.hi = N3.frac (19015078745) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G022082PE.getD 6 dflt).l.lo = q11EdgeS005G022082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G022082PE.getD 6 dflt).l.lo = N3.frac (246521946225) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G022082PE.getD 6 dflt).l.hi = q11EdgeS005G022082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G022082PE.getD 6 dflt).l.hi = N3.frac (246521946229) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G022082PE.getD 6 dflt).a.lo = q11EdgeS005G022082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G022082PE.getD 6 dflt).a.lo = N3.frac (-94006680721) (137438953472) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G022082PE.getD 6 dflt).a.hi = q11EdgeS005G022082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G022082PE.getD 6 dflt).a.hi = N3.frac (-376026722883) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-348855348001050000 : Int) * (246521946229 : Int) * (49534382866153112265417555968 : Int) = (-5375031208850870670971278125 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) = N3.frac (-5375031208850870670971278125) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-348855348001050000 : Int) * (246521946225 : Int) * (49534382866153112265417555968 : Int) = (-5375031208763656833971015625 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) = N3.frac (-5375031208763656833971015625) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-53908906070959803101 : Int) * (-376026722883 : Int) * (39627506292922489812334044774400 : Int) = (20271189284070478214491971060183 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi) = N3.frac (20271189284070478214491971060183) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-53908906070959803101 : Int) * (-94006680721 : Int) * (9906876573230622453083511193600 : Int) = (5067797321031096780140732715821 : Int) * 72082014035772753800 * 137438953472 := by decide +kernel
  have hBridge350 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo) = N3.frac (5067797321031096780140732715821) (9906876573230622453083511193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-5375031208850870670971278125 : Int) * 39627506292922489812334044774400 + (20271189284070478214491971060183 : Int) * 49534382866153112265417555968) * (39627506292922489812334044774400 : Int) = (15971164316989781677714948560183 : Int) * 49534382866153112265417555968 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) = N3.frac (15971164316989781677714948560183) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-5375031208763656833971015625 : Int) * 9906876573230622453083511193600 + (5067797321031096780140732715821 : Int) * 49534382866153112265417555968) * (9906876573230622453083511193600 : Int) = (3992791079278365413346529590821 : Int) * 49534382866153112265417555968 * 9906876573230622453083511193600 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) = N3.frac (3992791079278365413346529590821) (9906876573230622453083511193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G022082P07.g.lo = N3.frac (4431466353) (274877906944) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G022082P07.g.hi = N3.frac (2215733189) (137438953472) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G022082P07.l.lo = N3.frac (403729520611) (2199023255552) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G022082P07.l.hi = N3.frac (100932380211) (549755813888) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G022082P07.a.lo = N3.frac (-420403095733) (549755813888) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G022082P07.a.hi = N3.frac (-105100773933) (137438953472) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G022082PE.getD 7 dflt).g.lo = q11EdgeS005G022082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G022082PE.getD 7 dflt).g.lo = N3.frac (4431466353) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G022082PE.getD 7 dflt).g.hi = q11EdgeS005G022082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G022082PE.getD 7 dflt).g.hi = N3.frac (2215733189) (137438953472) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G022082PE.getD 7 dflt).l.lo = q11EdgeS005G022082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G022082PE.getD 7 dflt).l.lo = N3.frac (403729520611) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G022082PE.getD 7 dflt).l.hi = q11EdgeS005G022082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G022082PE.getD 7 dflt).l.hi = N3.frac (100932380211) (549755813888) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G022082PE.getD 7 dflt).a.lo = q11EdgeS005G022082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G022082PE.getD 7 dflt).a.lo = N3.frac (-420403095733) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G022082PE.getD 7 dflt).a.hi = q11EdgeS005G022082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G022082PE.getD 7 dflt).a.hi = N3.frac (-105100773933) (137438953472) := hBridge377.trans hBridge366
  have hInt379 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-348855348001050000 : Int) * (100932380211 : Int) * (12383595716538278066354388992 : Int) = (-2200675038942668589201346875 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge383 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) = N3.frac (-2200675038942668589201346875) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-348855348001050000 : Int) * (403729520611 : Int) * (49534382866153112265417555968 : Int) = (-8802700150690468351540096875 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) = N3.frac (-8802700150690468351540096875) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-53908906070959803101 : Int) * (-105100773933 : Int) * (9906876573230622453083511193600 : Int) = (5665867749939277522048393366233 : Int) * 72082014035772753800 * 137438953472 := by decide +kernel
  have hBridge393 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi) = N3.frac (5665867749939277522048393366233) (9906876573230622453083511193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-53908906070959803101 : Int) * (-420403095733 : Int) * (39627506292922489812334044774400 : Int) = (22663470999811018994264533268033 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo) = N3.frac (22663470999811018994264533268033) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-2200675038942668589201346875 : Int) * 9906876573230622453083511193600 + (5665867749939277522048393366233 : Int) * 12383595716538278066354388992) * (9906876573230622453083511193600 : Int) = (3905327718785142650687315866233 : Int) * 12383595716538278066354388992 * 9906876573230622453083511193600 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) = N3.frac (3905327718785142650687315866233) (9906876573230622453083511193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-8802700150690468351540096875 : Int) * 39627506292922489812334044774400 + (22663470999811018994264533268033 : Int) * 49534382866153112265417555968) * (39627506292922489812334044774400 : Int) = (15621310879258644313032455768033 : Int) * 49534382866153112265417555968 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) = N3.frac (15621310879258644313032455768033) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G022082P08.g.lo = N3.frac (-6229073647) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G022082P08.g.hi = N3.frac (-6229073645) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G022082P08.l.lo = N3.frac (140512467937) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G022082P08.l.hi = N3.frac (562049871751) (2199023255552) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G022082P08.a.lo = N3.frac (-917674787695) (1099511627776) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G022082P08.a.hi = N3.frac (-917674787693) (1099511627776) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G022082PE.getD 8 dflt).g.lo = q11EdgeS005G022082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G022082PE.getD 8 dflt).g.lo = N3.frac (-6229073647) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G022082PE.getD 8 dflt).g.hi = q11EdgeS005G022082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G022082PE.getD 8 dflt).g.hi = N3.frac (-6229073645) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G022082PE.getD 8 dflt).l.lo = q11EdgeS005G022082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G022082PE.getD 8 dflt).l.lo = N3.frac (140512467937) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G022082PE.getD 8 dflt).l.hi = q11EdgeS005G022082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G022082PE.getD 8 dflt).l.hi = N3.frac (562049871751) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G022082PE.getD 8 dflt).a.lo = q11EdgeS005G022082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G022082PE.getD 8 dflt).a.lo = N3.frac (-917674787695) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G022082PE.getD 8 dflt).a.hi = q11EdgeS005G022082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G022082PE.getD 8 dflt).a.hi = N3.frac (-917674787693) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-348855348001050000 : Int) * (562049871751 : Int) * (49534382866153112265417555968 : Int) = (-12254631475227539169583659375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) = N3.frac (-12254631475227539169583659375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-348855348001050000 : Int) * (140512467937 : Int) * (12383595716538278066354388992 : Int) = (-3063657868790532197958365625 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) = N3.frac (-3063657868790532197958365625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-53908906070959803101 : Int) * (-917674787693 : Int) * (79255012585844979624668089548800 : Int) = (49470843933429916103447258035993 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi) = N3.frac (49470843933429916103447258035993) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-53908906070959803101 : Int) * (-917674787695 : Int) * (15851002517168995924933617909760 : Int) = (9894168786707546783117835528439 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo) = N3.frac (9894168786707546783117835528439) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-12254631475227539169583659375 : Int) * 79255012585844979624668089548800 + (49470843933429916103447258035993 : Int) * 49534382866153112265417555968) * (79255012585844979624668089548800 : Int) = (29863433573065853432113403035993 : Int) * 49534382866153112265417555968 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi)) = N3.frac (29863433573065853432113403035993) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-3063657868790532197958365625 : Int) * 15851002517168995924933617909760 + (9894168786707546783117835528439 : Int) * 12383595716538278066354388992) * (15851002517168995924933617909760 : Int) = (5972686714655665569731127528439 : Int) * 12383595716538278066354388992 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo)) = N3.frac (5972686714655665569731127528439) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G022082F00.g.lo = N3.frac (-391629703) (17179869184) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G022082F00.g.hi = N3.frac (-25064300517) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G022082F00.l.lo = N3.frac (44344653309) (274877906944) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G022082F00.l.hi = N3.frac (354757227663) (2199023255552) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G022082F00.a.lo = N3.frac (814672844467) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G022082F00.a.hi = N3.frac (814672844469) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G022082FE.getD 0 dflt).g.lo = q11EdgeS005G022082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G022082FE.getD 0 dflt).g.lo = N3.frac (-391629703) (17179869184) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G022082FE.getD 0 dflt).g.hi = q11EdgeS005G022082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G022082FE.getD 0 dflt).g.hi = N3.frac (-25064300517) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G022082FE.getD 0 dflt).l.lo = q11EdgeS005G022082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G022082FE.getD 0 dflt).l.lo = N3.frac (44344653309) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G022082FE.getD 0 dflt).l.hi = q11EdgeS005G022082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G022082FE.getD 0 dflt).l.hi = N3.frac (354757227663) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G022082FE.getD 0 dflt).a.lo = q11EdgeS005G022082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G022082FE.getD 0 dflt).a.lo = N3.frac (814672844467) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G022082FE.getD 0 dflt).a.hi = q11EdgeS005G022082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G022082FE.getD 0 dflt).a.hi = N3.frac (814672844469) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-348855348001050000 : Int) * (354757227663 : Int) * (49534382866153112265417555968 : Int) = (-7734934757016474175815384375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) = N3.frac (-7734934757016474175815384375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-348855348001050000 : Int) * (44344653309 : Int) * (6191797858269139033177194496 : Int) = (-966866841381069276123403125 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) = N3.frac (-966866841381069276123403125) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-53908906070959803101 : Int) * (814672844469 : Int) * (79255012585844979624668089548800 : Int) = (-43918121851040965549251836898369 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi) = N3.frac (-43918121851040965549251836898369) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-53908906070959803101 : Int) * (814672844467 : Int) * (79255012585844979624668089548800 : Int) = (-43918121850933147737109917292167 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo) = N3.frac (-43918121850933147737109917292167) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-7734934757016474175815384375 : Int) * 79255012585844979624668089548800 + (-43918121851040965549251836898369 : Int) * 49534382866153112265417555968) * (79255012585844979624668089548800 : Int) = (-56294017462267324230556451898369 : Int) * 49534382866153112265417555968 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) = N3.frac (-56294017462267324230556451898369) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-966866841381069276123403125 : Int) * 79255012585844979624668089548800 + (-43918121850933147737109917292167 : Int) * 6191797858269139033177194496) * (79255012585844979624668089548800 : Int) = (-56294017420610834471489477292167 : Int) * 6191797858269139033177194496 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) = N3.frac (-56294017420610834471489477292167) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G022082F01.g.lo = N3.frac (227474468667) (549755813888) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G022082F01.g.hi = N3.frac (454948937339) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G022082F01.l.lo = N3.frac (189395045127) (274877906944) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G022082F01.l.hi = N3.frac (757580180509) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G022082F01.a.lo = N3.frac (1231923801757) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G022082F01.a.hi = N3.frac (1231923801759) (1099511627776) := by simp only [q11EdgeS005G022082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G022082FE.getD 1 dflt).g.lo = q11EdgeS005G022082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G022082FE.getD 1 dflt).g.lo = N3.frac (227474468667) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G022082FE.getD 1 dflt).g.hi = q11EdgeS005G022082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G022082FE.getD 1 dflt).g.hi = N3.frac (454948937339) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G022082FE.getD 1 dflt).l.lo = q11EdgeS005G022082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G022082FE.getD 1 dflt).l.lo = N3.frac (189395045127) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G022082FE.getD 1 dflt).l.hi = q11EdgeS005G022082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G022082FE.getD 1 dflt).l.hi = N3.frac (757580180509) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G022082FE.getD 1 dflt).a.lo = q11EdgeS005G022082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G022082FE.getD 1 dflt).a.lo = N3.frac (1231923801757) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G022082FE.getD 1 dflt).a.hi = q11EdgeS005G022082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G022082FE.getD 1 dflt).a.hi = N3.frac (1231923801759) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-348855348001050000 : Int) * (757580180509 : Int) * (24767191433076556132708777984 : Int) = (-16517868594385341957595903125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) = N3.frac (-16517868594385341957595903125) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-348855348001050000 : Int) * (189395045127 : Int) * (6191797858269139033177194496 : Int) = (-4129467148590884624586459375 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) = N3.frac (-4129467148590884624586459375) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-53908906070959803101 : Int) * (1231923801759 : Int) * (79255012585844979624668089548800 : Int) = (-66411664515605636062253997454659 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi) = N3.frac (-66411664515605636062253997454659) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-53908906070959803101 : Int) * (1231923801757 : Int) * (79255012585844979624668089548800 : Int) = (-66411664515497818250112077848457 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo) = N3.frac (-66411664515497818250112077848457) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-16517868594385341957595903125 : Int) * 79255012585844979624668089548800 + (-66411664515605636062253997454659 : Int) * 24767191433076556132708777984) * (79255012585844979624668089548800 : Int) = (-119268844017638730326560887454659 : Int) * 24767191433076556132708777984 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) = N3.frac (-119268844017638730326560887454659) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-4129467148590884624586459375 : Int) * 79255012585844979624668089548800 + (-66411664515497818250112077848457 : Int) * 6191797858269139033177194496) * (79255012585844979624668089548800 : Int) = (-119268844017461141444818757848457 : Int) * 6191797858269139033177194496 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) = N3.frac (-119268844017461141444818757848457) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G022082F02.g.lo = N3.frac (1435189023941) (1099511627776) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G022082F02.g.hi = N3.frac (717594511973) (549755813888) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G022082F02.l.lo = N3.frac (2359910762181) (2199023255552) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G022082F02.l.hi = N3.frac (2359910762183) (2199023255552) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G022082F02.a.lo = N3.frac (698092189855) (549755813888) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G022082F02.a.hi = N3.frac (21815380933) (17179869184) := by simp only [q11EdgeS005G022082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G022082FE.getD 2 dflt).g.lo = q11EdgeS005G022082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G022082FE.getD 2 dflt).g.lo = N3.frac (1435189023941) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G022082FE.getD 2 dflt).g.hi = q11EdgeS005G022082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G022082FE.getD 2 dflt).g.hi = N3.frac (717594511973) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G022082FE.getD 2 dflt).l.lo = q11EdgeS005G022082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G022082FE.getD 2 dflt).l.lo = N3.frac (2359910762181) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G022082FE.getD 2 dflt).l.hi = q11EdgeS005G022082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G022082FE.getD 2 dflt).l.hi = N3.frac (2359910762183) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G022082FE.getD 2 dflt).a.lo = q11EdgeS005G022082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G022082FE.getD 2 dflt).a.lo = N3.frac (698092189855) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G022082FE.getD 2 dflt).a.hi = q11EdgeS005G022082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G022082FE.getD 2 dflt).a.hi = N3.frac (21815380933) (17179869184) := hBridge569.trans hBridge558
  have hInt571 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-348855348001050000 : Int) * (2359910762183 : Int) * (49534382866153112265417555968 : Int) = (-51454218137048350686518259375 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) = N3.frac (-51454218137048350686518259375) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-348855348001050000 : Int) * (2359910762181 : Int) * (49534382866153112265417555968 : Int) = (-51454218137004743768018128125 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) = N3.frac (-51454218137004743768018128125) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1238359571653827806635438899200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-53908906070959803101 : Int) * (21815380933 : Int) * (1238359571653827806635438899200 : Int) = (-1176043321619304433578989673233 : Int) * 72082014035772753800 * 17179869184 := by decide +kernel
  have hBridge585 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi) = N3.frac (-1176043321619304433578989673233) (1238359571653827806635438899200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-53908906070959803101 : Int) * (698092189855 : Int) * (7925501258584497962466808954880 : Int) = (-7526677258352766593691341948071 : Int) * 72082014035772753800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo) = N3.frac (-7526677258352766593691341948071) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1238359571653827806635438899200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (154794946456728475829429862400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-51454218137048350686518259375 : Int) * 1238359571653827806635438899200 + (-1176043321619304433578989673233 : Int) * 49534382866153112265417555968) * (154794946456728475829429862400 : Int) = (-307799846880689150092743269701 : Int) * 49534382866153112265417555968 * 1238359571653827806635438899200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) = N3.frac (-307799846880689150092743269701) (154794946456728475829429862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-51454218137004743768018128125 : Int) * 7925501258584497962466808954880 + (-7526677258352766593691341948071 : Int) * 49534382866153112265417555968) * (7925501258584497962466808954880 : Int) = (-15759352160273525596574242448071 : Int) * 49534382866153112265417555968 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) = N3.frac (-15759352160273525596574242448071) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G022082F03.g.lo = N3.frac (1389513573929) (549755813888) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G022082F03.g.hi = N3.frac (347378393483) (137438953472) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G022082F03.l.lo = N3.frac (1493861858965) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G022082F03.l.hi = N3.frac (746930929483) (549755813888) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G022082F03.a.lo = N3.frac (1480036667043) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G022082F03.a.hi = N3.frac (1480036667045) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G022082FE.getD 3 dflt).g.lo = q11EdgeS005G022082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G022082FE.getD 3 dflt).g.lo = N3.frac (1389513573929) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G022082FE.getD 3 dflt).g.hi = q11EdgeS005G022082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G022082FE.getD 3 dflt).g.hi = N3.frac (347378393483) (137438953472) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G022082FE.getD 3 dflt).l.lo = q11EdgeS005G022082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G022082FE.getD 3 dflt).l.lo = N3.frac (1493861858965) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G022082FE.getD 3 dflt).l.hi = q11EdgeS005G022082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G022082FE.getD 3 dflt).l.hi = N3.frac (746930929483) (549755813888) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G022082FE.getD 3 dflt).a.lo = q11EdgeS005G022082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G022082FE.getD 3 dflt).a.lo = N3.frac (1480036667043) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G022082FE.getD 3 dflt).a.hi = q11EdgeS005G022082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G022082FE.getD 3 dflt).a.hi = N3.frac (1480036667045) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-348855348001050000 : Int) * (746930929483 : Int) * (12383595716538278066354388992 : Int) = (-16285678083596231409997321875 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge623 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) = N3.frac (-16285678083596231409997321875) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-348855348001050000 : Int) * (1493861858965 : Int) * (24767191433076556132708777984 : Int) = (-32571356167170659360744578125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) = N3.frac (-32571356167170659360744578125) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-53908906070959803101 : Int) * (1480036667045 : Int) * (15851002517168995924933617909760 : Int) = (-15957431533061062649154699101309 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi) = N3.frac (-15957431533061062649154699101309) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-53908906070959803101 : Int) * (1480036667043 : Int) * (79255012585844979624668089548800 : Int) = (-79787157665197495433631575900343 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo) = N3.frac (-79787157665197495433631575900343) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-16285678083596231409997321875 : Int) * 15851002517168995924933617909760 + (-15957431533061062649154699101309 : Int) * 12383595716538278066354388992) * (15851002517168995924933617909760 : Int) = (-36803099480064238853951271101309 : Int) * 12383595716538278066354388992 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) = N3.frac (-36803099480064238853951271101309) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-32571356167170659360744578125 : Int) * 79255012585844979624668089548800 + (-79787157665197495433631575900343 : Int) * 24767191433076556132708777984) * (79255012585844979624668089548800 : Int) = (-184015497400143605388014225900343 : Int) * 24767191433076556132708777984 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) = N3.frac (-184015497400143605388014225900343) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G022082F04.g.lo = N3.frac (4400806677459) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G022082F04.g.hi = N3.frac (4400806677651) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G022082F04.l.lo = N3.frac (1740840508751) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G022082F04.l.hi = N3.frac (3481681017581) (2199023255552) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G022082F04.a.lo = N3.frac (1530352219719) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G022082F04.a.hi = N3.frac (1530352219721) (1099511627776) := by simp only [q11EdgeS005G022082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G022082FE.getD 4 dflt).g.lo = q11EdgeS005G022082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G022082FE.getD 4 dflt).g.lo = N3.frac (4400806677459) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G022082FE.getD 4 dflt).g.hi = q11EdgeS005G022082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G022082FE.getD 4 dflt).g.hi = N3.frac (4400806677651) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G022082FE.getD 4 dflt).l.lo = q11EdgeS005G022082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G022082FE.getD 4 dflt).l.lo = N3.frac (1740840508751) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G022082FE.getD 4 dflt).l.hi = q11EdgeS005G022082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G022082FE.getD 4 dflt).l.hi = N3.frac (3481681017581) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G022082FE.getD 4 dflt).a.lo = q11EdgeS005G022082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G022082FE.getD 4 dflt).a.lo = N3.frac (1530352219719) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G022082FE.getD 4 dflt).a.hi = q11EdgeS005G022082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G022082FE.getD 4 dflt).a.hi = N3.frac (1530352219721) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-348855348001050000 : Int) * (3481681017581 : Int) * (49534382866153112265417555968 : Int) = (-75912690188554352391028753125 : Int) * 360410070178863769 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) = N3.frac (-75912690188554352391028753125) (49534382866153112265417555968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-348855348001050000 : Int) * (1740840508751 : Int) * (24767191433076556132708777984 : Int) = (-37956345093415939555136784375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) = N3.frac (-37956345093415939555136784375) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-53908906070959803101 : Int) * (1530352219721 : Int) * (79255012585844979624668089548800 : Int) = (-82499614068424227412580449154821 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi) = N3.frac (-82499614068424227412580449154821) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-53908906070959803101 : Int) * (1530352219719 : Int) * (79255012585844979624668089548800 : Int) = (-82499614068316409600438529548619 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo) = N3.frac (-82499614068316409600438529548619) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (49534382866153112265417555968 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-75912690188554352391028753125 : Int) * 79255012585844979624668089548800 + (-82499614068424227412580449154821 : Int) * 49534382866153112265417555968) * (79255012585844979624668089548800 : Int) = (-203959918370111191238226454154821 : Int) * 49534382866153112265417555968 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) = N3.frac (-203959918370111191238226454154821) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-37956345093415939555136784375 : Int) * 79255012585844979624668089548800 + (-82499614068316409600438529548619 : Int) * 24767191433076556132708777984) * (79255012585844979624668089548800 : Int) = (-203959918367247416176876239548619 : Int) * 24767191433076556132708777984 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) = N3.frac (-203959918367247416176876239548619) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G022082E0.g.lo = N3.frac (-20028661745) (549755813888) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G022082E0.g.hi = N3.frac (-40057323487) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G022082E0.l.lo = N3.frac (-97403379355) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G022082E0.l.hi = N3.frac (-48701689677) (549755813888) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G022082E0.a.lo = N3.frac (358495754241) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G022082E0.a.hi = N3.frac (358495754243) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-348855348001050000 : Int) * (-48701689677 : Int) * (12383595716538278066354388992 : Int) = (1061865306281811210635053125 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) = N3.frac (1061865306281811210635053125) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-348855348001050000 : Int) * (-97403379355 : Int) * (24767191433076556132708777984 : Int) = (2123730612585425880520171875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) = N3.frac (2123730612585425880520171875) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-53908906070959803101 : Int) * (358495754243 : Int) * (79255012585844979624668089548800 : Int) = (-19326113942323776291627765307543 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi) = N3.frac (-19326113942323776291627765307543) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-53908906070959803101 : Int) * (358495754241 : Int) * (79255012585844979624668089548800 : Int) = (-19326113942215958479485845701341 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo) = N3.frac (-19326113942215958479485845701341) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((1061865306281811210635053125 : Int) * 79255012585844979624668089548800 + (-19326113942323776291627765307543 : Int) * 12383595716538278066354388992) * (79255012585844979624668089548800 : Int) = (-12530175982120184543563425307543 : Int) * 12383595716538278066354388992 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) = N3.frac (-12530175982120184543563425307543) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((2123730612585425880520171875 : Int) * 79255012585844979624668089548800 + (-19326113942215958479485845701341 : Int) * 24767191433076556132708777984) * (79255012585844979624668089548800 : Int) = (-12530175981942595661821295701341 : Int) * 24767191433076556132708777984 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) = N3.frac (-12530175981942595661821295701341) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G022082E2.g.lo = N3.frac (-391440252875) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G022082E2.g.hi = N3.frac (-195720126435) (549755813888) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G022082E2.l.lo = N3.frac (714043823795) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G022082E2.l.hi = N3.frac (178510955949) (274877906944) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G022082E2.a.lo = N3.frac (-1210347522605) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G022082E2.a.hi = N3.frac (-1210347522603) (1099511627776) := by simp only [q11EdgeS005G022082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-348855348001050000 : Int) * (178510955949 : Int) * (6191797858269139033177194496 : Int) = (-3892156353724281359734153125 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge743 : (q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) = N3.frac (-3892156353724281359734153125) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-348855348001050000 : Int) * (714043823795 : Int) * (24767191433076556132708777984 : Int) = (-15568625414875321979686546875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) = N3.frac (-15568625414875321979686546875) (24767191433076556132708777984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-53908906070959803101 : Int) * (-1210347522603 : Int) * (79255012585844979624668089548800 : Int) = (65248510909224024205692026991903 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi) = N3.frac (65248510909224024205692026991903) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (72082014035772753800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-53908906070959803101 : Int) * (-1210347522605 : Int) * (15851002517168995924933617909760 : Int) = (13049702181866368403566789319621 : Int) * 72082014035772753800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo) = N3.frac (13049702181866368403566789319621) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-3892156353724281359734153125 : Int) * 79255012585844979624668089548800 + (65248510909224024205692026991903 : Int) * 6191797858269139033177194496) * (79255012585844979624668089548800 : Int) = (15428909581553222801094866991903 : Int) * 6191797858269139033177194496 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)) = N3.frac (15428909581553222801094866991903) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (24767191433076556132708777984 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-15568625414875321979686546875 : Int) * 15851002517168995924933617909760 + (13049702181866368403566789319621 : Int) * 24767191433076556132708777984) * (15851002517168995924933617909760 : Int) = (3085781916346162336567399319621 : Int) * 24767191433076556132708777984 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)) = N3.frac (3085781916346162336567399319621) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((1976400853257128769736920287317 : Int) * 79255012585844979624668089548800 - (16186907443572200865697100308177 : Int) * 19813753146461244906167022387200) * (79255012585844979624668089548800 : Int) = (-8281304030543685786749419158909 : Int) * 19813753146461244906167022387200 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))) = N3.frac (-8281304030543685786749419158909) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((790560341449686874829369575547 : Int) * 3170200503433799184986723581952 - (647476297696712680382081228079 : Int) * 7925501258584497962466808954880) * (15851002517168995924933617909760 : Int) = (-1656260805584189652251666989301 : Int) * 7925501258584497962466808954880 * 3170200503433799184986723581952 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))) = N3.frac (-1656260805584189652251666989301) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-8281304030543685786749419158909 : Int) * (2476719143307655613270877798400000000000000 : Int) = (-19323042737935266835748644704121 : Int) * 93750000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)))) = N3.frac (-19323042737935266835748644704121) (2476719143307655613270877798400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-1656260805584189652251666989301 : Int) * (1486031485984593367962526679040000000000000 : Int) = (-11593825639089327565761668925107 : Int) * 93750000000 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)))) = N3.frac (-11593825639089327565761668925107) (1486031485984593367962526679040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 2476719143307655613270877798400000000000000 + (-19323042737935266835748644704121 : Int) * 1) * (2476719143307655613270877798400000000000000 : Int) = (-19323042737935266835748644704121 : Int) * 1 * 2476719143307655613270877798400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) = N3.frac (-19323042737935266835748644704121) (2476719143307655613270877798400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 1486031485984593367962526679040000000000000 + (-11593825639089327565761668925107 : Int) * 1) * (1486031485984593367962526679040000000000000 : Int) = (-11593825639089327565761668925107 : Int) * 1 * 1486031485984593367962526679040000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) = N3.frac (-11593825639089327565761668925107) (1486031485984593367962526679040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((647476297696712680382081228079 : Int) * 39627506292922489812334044774400 - (11353283404104170706980898796167 : Int) * 3170200503433799184986723581952) * (79255012585844979624668089548800 : Int) = (-6519659365790524404409766890359 : Int) * 3170200503433799184986723581952 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))) = N3.frac (-6519659365790524404409766890359) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((16186907443572200865697100308177 : Int) * 19813753146461244906167022387200 - (5676641701981523981954838246533 : Int) * 79255012585844979624668089548800) * (15851002517168995924933617909760 : Int) = (-1303931872870779012424450535591 : Int) * 79255012585844979624668089548800 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))) = N3.frac (-1303931872870779012424450535591) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-6519659365790524404409766890359 : Int) * (1 : Int) = (0 : Int) * 1 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1303931872870779012424450535591 : Int) * (1 : Int) = (0 : Int) * 1 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-19323042737935266835748644704121 : Int) * 1 + (0 : Int) * 2476719143307655613270877798400000000000000) * (2476719143307655613270877798400000000000000 : Int) = (-19323042737935266835748644704121 : Int) * 2476719143307655613270877798400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) = N3.frac (-19323042737935266835748644704121) (2476719143307655613270877798400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-11593825639089327565761668925107 : Int) * 1 + (0 : Int) * 1486031485984593367962526679040000000000000) * (1486031485984593367962526679040000000000000 : Int) = (-11593825639089327565761668925107 : Int) * 1486031485984593367962526679040000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) = N3.frac (-11593825639089327565761668925107) (1486031485984593367962526679040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (1981375314646124490616702238720 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((5676641701981523981954838246533 : Int) * 19813753146461244906167022387200 - (6842892079780832393725724475403 : Int) * 19813753146461244906167022387200) * (1981375314646124490616702238720 : Int) = (-116625037779930841177088622887 : Int) * 19813753146461244906167022387200 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))) = N3.frac (-116625037779930841177088622887) (1981375314646124490616702238720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((11353283404104170706980898796167 : Int) * 7925501258584497962466808954880 - (2737156831894574069316076829541 : Int) * 39627506292922489812334044774400) * (19813753146461244906167022387200 : Int) = (-1166250377684349819799742675769 : Int) * 39627506292922489812334044774400 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))) = N3.frac (-1166250377684349819799742675769) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (1981375314646124490616702238720 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (29720629719691867359250533580800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-116625037779930841177088622887 : Int) * (29720629719691867359250533580800000000000 : Int) = (-502433054516081294782565376594643612411 : Int) * 15000000000 * 1981375314646124490616702238720 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)))) = N3.frac (-502433054516081294782565376594643612411) (29720629719691867359250533580800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (99068765732306224530835111936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-1166250377684349819799742675769 : Int) * (99068765732306224530835111936000000000000 : Int) = (-1674776848221853039639564876423793494519 : Int) * 15000000000 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)))) = N3.frac (-1674776848221853039639564876423793494519) (99068765732306224530835111936000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (29720629719691867359250533580800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (7430157429922966839812633395200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-19323042737935266835748644704121 : Int) * 29720629719691867359250533580800000000000 + (-502433054516081294782565376594643612411 : Int) * 2476719143307655613270877798400000000000000) * (7430157429922966839812633395200000000000000 : Int) = (-125608263686989451909447144655906837215113 : Int) * 2476719143307655613270877798400000000000000 * 29720629719691867359250533580800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) = N3.frac (-125608263686989451909447144655906837215113) (7430157429922966839812633395200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (1486031485984593367962526679040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (99068765732306224530835111936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (371507871496148341990631669760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-11593825639089327565761668925107 : Int) * 99068765732306224530835111936000000000000 + (-1674776848221853039639564876423793494519 : Int) * 1486031485984593367962526679040000000000000) * (371507871496148341990631669760000000000000 : Int) = (-6280413183730405308420700178029642835723 : Int) * 1486031485984593367962526679040000000000000 * 99068765732306224530835111936000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) = N3.frac (-6280413183730405308420700178029642835723) (371507871496148341990631669760000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((2737156831894574069316076829541 : Int) * 15851002517168995924933617909760 - (6058937516915240984635722435913 : Int) * 7925501258584497962466808954880) * (15851002517168995924933617909760 : Int) = (-584623853126092846003568776831 : Int) * 7925501258584497962466808954880 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))) = N3.frac (-584623853126092846003568776831) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((6842892079780832393725724475403 : Int) * 79255012585844979624668089548800 - (30294687584398616041436482573363 : Int) * 19813753146461244906167022387200) * (79255012585844979624668089548800 : Int) = (-2923119265275286466533584671751 : Int) * 19813753146461244906167022387200 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))) = N3.frac (-2923119265275286466533584671751) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (5944125943938373471850106716160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-584623853126092846003568776831 : Int) * (5944125943938373471850106716160000000000000 : Int) = (-120981554190922864659276999122734287297599 : Int) * 375000000000 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)))) = N3.frac (-120981554190922864659276999122734287297599) (5944125943938373471850106716160000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-2923119265275286466533584671751 : Int) * (9906876573230622453083511193600000000000000 : Int) = (-201635923627038048105668844894697498330093 : Int) * 375000000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)))) = N3.frac (-201635923627038048105668844894697498330093) (9906876573230622453083511193600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (7430157429922966839812633395200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (5944125943938373471850106716160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-125608263686989451909447144655906837215113 : Int) * 5944125943938373471850106716160000000000000 + (-120981554190922864659276999122734287297599 : Int) * 7430157429922966839812633395200000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1107340825702572130934173574237298785348447 : Int) * 7430157429922966839812633395200000000000000 * 5944125943938373471850106716160000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) = N3.frac (-1107340825702572130934173574237298785348447) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (371507871496148341990631669760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-6280413183730405308420700178029642835723 : Int) * 9906876573230622453083511193600000000000000 + (-201635923627038048105668844894697498330093 : Int) * 371507871496148341990631669760000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1107340825579546568990662548926463921848119 : Int) * 371507871496148341990631669760000000000000 * 9906876573230622453083511193600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) = N3.frac (-1107340825579546568990662548926463921848119) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (247671914330765561327087779840 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((30294687584398616041436482573363 : Int) * 247671914330765561327087779840 - (99126607002083786735261644793 : Int) * 79255012585844979624668089548800) * (79255012585844979624668089548800 : Int) = (-1425826656268195713847243760397 : Int) * 79255012585844979624668089548800 * 247671914330765561327087779840 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))) = N3.frac (-1425826656268195713847243760397) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((6058937516915240984635722435913 : Int) * 39627506292922489812334044774400 - (15860257120244611436770798363779 : Int) * 15851002517168995924933617909760) * (79255012585844979624668089548800 : Int) = (-1425826655913017950362984547993 : Int) * 15851002517168995924933617909760 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))) = N3.frac (-1425826655913017950362984547993) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (198137531464612449061670223872000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1425826656268195713847243760397 : Int) * (198137531464612449061670223872000000000000 : Int) = (-2479552400926852865288377503122096467763 : Int) * 7500000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)))) = N3.frac (-2479552400926852865288377503122096467763) (198137531464612449061670223872000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (594412594393837347185010671616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1425826655913017950362984547993 : Int) * (594412594393837347185010671616000000000000 : Int) = (-7438657200927566426729594968415031089141 : Int) * 7500000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)))) = N3.frac (-7438657200927566426729594968415031089141) (594412594393837347185010671616000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (198137531464612449061670223872000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-1107340825702572130934173574237298785348447 : Int) * 198137531464612449061670223872000000000000 + (-2479552400926852865288377503122096467763 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1479273685841600060727430199705613255512897 : Int) * 29720629719691867359250533580800000000000000 * 198137531464612449061670223872000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) = N3.frac (-1479273685841600060727430199705613255512897) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (594412594393837347185010671616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-1107340825579546568990662548926463921848119 : Int) * 594412594393837347185010671616000000000000 + (-7438657200927566426729594968415031089141 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1479273685625924890327142297347215476305169 : Int) * 29720629719691867359250533580800000000000000 * 594412594393837347185010671616000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) = N3.frac (-1479273685625924890327142297347215476305169) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((15860257120244611436770798363779 : Int) * 9906876573230622453083511193600 - (3992791079278365413346529590821 : Int) * 39627506292922489812334044774400) * (7925501258584497962466808954880 : Int) = (-22181439373770043323063999901 : Int) * 39627506292922489812334044774400 * 9906876573230622453083511193600 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))) = N3.frac (-22181439373770043323063999901) (7925501258584497962466808954880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (247671914330765561327087779840 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((99126607002083786735261644793 : Int) * 39627506292922489812334044774400 - (15971164316989781677714948560183 : Int) * 247671914330765561327087779840) * (39627506292922489812334044774400 : Int) = (-110907196656375800073085393303 : Int) * 247671914330765561327087779840 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))) = N3.frac (-110907196656375800073085393303) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (743015742992296683981263339520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-22181439373770043323063999901 : Int) * (743015742992296683981263339520000000000000 : Int) = (-1783713826769689584053130960449928548431 : Int) * 93750000000 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)))) = N3.frac (-1783713826769689584053130960449928548431) (743015742992296683981263339520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-110907196656375800073085393303 : Int) * (3715078714961483419906316697600000000000000 : Int) = (-8918569116762381131048489888736491246893 : Int) * 93750000000 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)))) = N3.frac (-8918569116762381131048489888736491246893) (3715078714961483419906316697600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (743015742992296683981263339520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1479273685841600060727430199705613255512897 : Int) * 743015742992296683981263339520000000000000 + (-1783713826769689584053130960449928548431 : Int) * 29720629719691867359250533580800000000000000) * (9906876573230622453083511193600000000000000 : Int) = (-516874079637462548029851812707870132483379 : Int) * 29720629719691867359250533580800000000000000 * 743015742992296683981263339520000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) = N3.frac (-516874079637462548029851812707870132483379) (9906876573230622453083511193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1479273685625924890327142297347215476305169 : Int) * 3715078714961483419906316697600000000000000 + (-8918569116762381131048489888736491246893 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1550622238560023939375530216457107406280313 : Int) * 29720629719691867359250533580800000000000000 * 3715078714961483419906316697600000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) = N3.frac (-1550622238560023939375530216457107406280313) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (792550125858449796246680895488 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((15971164316989781677714948560183 : Int) * 39627506292922489812334044774400 - (15621310879258644313032455768033 : Int) * 39627506292922489812334044774400) * (792550125858449796246680895488 : Int) = (6997068754622747293649855843 : Int) * 39627506292922489812334044774400 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))) = N3.frac (6997068754622747293649855843) (792550125858449796246680895488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (2476719143307655613270877798400 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((3992791079278365413346529590821 : Int) * 9906876573230622453083511193600 - (3905327718785142650687315866233 : Int) * 9906876573230622453083511193600) * (2476719143307655613270877798400 : Int) = (21865840123305690664803431147 : Int) * 9906876573230622453083511193600 * 9906876573230622453083511193600 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))) = N3.frac (21865840123305690664803431147) (2476719143307655613270877798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (792550125858449796246680895488 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (74301574299229668398126333952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (6997068754622747293649855843 : Int) * (74301574299229668398126333952000000000000 : Int) = (655975195738885490025051237987600144157 : Int) * 93750000000 * 792550125858449796246680895488 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)))) = N3.frac (655975195738885490025051237987600144157) (74301574299229668398126333952000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (2476719143307655613270877798400 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (232192419685092713744144793600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (21865840123305690664803431147 : Int) * (232192419685092713744144793600000000000000 : Int) = (2049922511538042659702015979366446568853 : Int) * 93750000000 * 2476719143307655613270877798400 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)))) = N3.frac (2049922511538042659702015979366446568853) (232192419685092713744144793600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (74301574299229668398126333952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-516874079637462548029851812707870132483379 : Int) * 74301574299229668398126333952000000000000 + (655975195738885490025051237987600144157 : Int) * 9906876573230622453083511193600000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1288232160616833448079534942928570339787337 : Int) * 9906876573230622453083511193600000000000000 * 74301574299229668398126333952000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) = N3.frac (-1288232160616833448079534942928570339787337) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (232192419685092713744144793600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1550622238560023939375530216457107406280313 : Int) * 232192419685092713744144793600000000000000 + (2049922511538042659702015979366446568853 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-1288232157083154478933672171098202245467129 : Int) * 29720629719691867359250533580800000000000000 * 232192419685092713744144793600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) = N3.frac (-1288232157083154478933672171098202245467129) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((3905327718785142650687315866233 : Int) * 15851002517168995924933617909760 - (5972686714655665569731127528439 : Int) * 9906876573230622453083511193600) * (79255012585844979624668089548800 : Int) = (1379188177002813356842889287669 : Int) * 9906876573230622453083511193600 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) = N3.frac (1379188177002813356842889287669) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((15621310879258644313032455768033 : Int) * 79255012585844979624668089548800 - (29863433573065853432113403035993 : Int) * 39627506292922489812334044774400) * (79255012585844979624668089548800 : Int) = (1379188185451435193951508500073 : Int) * 39627506292922489812334044774400 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) = N3.frac (1379188185451435193951508500073) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (7430157429922966839812633395200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (1379188177002813356842889287669 : Int) * (7430157429922966839812633395200000000000000 : Int) = (129298891592634564027018057362125860712331 : Int) * 93750000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo)))) = N3.frac (129298891592634564027018057362125860712331) (7430157429922966839812633395200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (1379188185451435193951508500073 : Int) * (2476719143307655613270877798400000000000000 : Int) = (43099630794897620415834162229297413833309 : Int) * 93750000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi)))) = N3.frac (43099630794897620415834162229297413833309) (2476719143307655613270877798400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (7430157429922966839812633395200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1288232160616833448079534942928570339787337 : Int) * 7430157429922966839812633395200000000000000 + (129298891592634564027018057362125860712331 : Int) * 29720629719691867359250533580800000000000000) * (9906876573230622453083511193600000000000000 : Int) = (-257012198082098397323820904493355632312671 : Int) * 29720629719691867359250533580800000000000000 * 7430157429922966839812633395200000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))))) = N3.frac (-257012198082098397323820904493355632312671) (9906876573230622453083511193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (2476719143307655613270877798400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-1288232157083154478933672171098202245467129 : Int) * 2476719143307655613270877798400000000000000 + (43099630794897620415834162229297413833309 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-771036587544383033943662224346633279467421 : Int) * 29720629719691867359250533580800000000000000 * 2476719143307655613270877798400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))))) = N3.frac (-771036587544383033943662224346633279467421) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-119268844017638730326560887454659 : Int) * 79255012585844979624668089548800 - (-56294017420610834471489477292167 : Int) * 79255012585844979624668089548800) * (19813753146461244906167022387200 : Int) = (-15743706649256973963767852540623 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))) = N3.frac (-15743706649256973963767852540623) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-119268844017461141444818757848457 : Int) * 79255012585844979624668089548800 - (-56294017462267324230556451898369 : Int) * 79255012585844979624668089548800) * (9906876573230622453083511193600 : Int) = (-7871853319399227151782788243761 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))) = N3.frac (-7871853319399227151782788243761) (9906876573230622453083511193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-15743706649256973963767852540623 : Int) * (3715078714961483419906316697600000000000000 : Int) = (-2297150710058638669618024929189488353852793 : Int) * 187500000000 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)))) = N3.frac (-2297150710058638669618024929189488353852793) (3715078714961483419906316697600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (9906876573230622453083511193600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (1857539357480741709953158348800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-7871853319399227151782788243761 : Int) * (1857539357480741709953158348800000000000000 : Int) = (-1148575354266322526026064776509463376354951 : Int) * 187500000000 * 9906876573230622453083511193600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)))) = N3.frac (-1148575354266322526026064776509463376354951) (1857539357480741709953158348800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3715078714961483419906316697600000000000000 + (-2297150710058638669618024929189488353852793 : Int) * 1) * (3715078714961483419906316697600000000000000 : Int) = (-2297150710058638669618024929189488353852793 : Int) * 1 * 3715078714961483419906316697600000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) = N3.frac (-2297150710058638669618024929189488353852793) (3715078714961483419906316697600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (1857539357480741709953158348800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (1857539357480741709953158348800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 1857539357480741709953158348800000000000000 + (-1148575354266322526026064776509463376354951 : Int) * 1) * (1857539357480741709953158348800000000000000 : Int) = (-1148575354266322526026064776509463376354951 : Int) * 1 * 1857539357480741709953158348800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) = N3.frac (-1148575354266322526026064776509463376354951) (1857539357480741709953158348800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (154794946456728475829429862400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-307799846880689150092743269701 : Int) * 79255012585844979624668089548800 - (-119268844017461141444818757848457 : Int) * 154794946456728475829429862400) * (15851002517168995924933617909760 : Int) = (-7664935517090340680533159247691 : Int) * 154794946456728475829429862400 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))) = N3.frac (-7664935517090340680533159247691) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-15759352160273525596574242448071 : Int) * 79255012585844979624668089548800 - (-119268844017638730326560887454659 : Int) * 7925501258584497962466808954880) * (79255012585844979624668089548800 : Int) = (-38324677585096525639181537026051 : Int) * 7925501258584497962466808954880 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))) = N3.frac (-38324677585096525639181537026051) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (1585100251716899592493361790976000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-7664935517090340680533159247691 : Int) * (1585100251716899592493361790976000000000000 : Int) = (-166604700071776899170127890901006769335157 : Int) * 300000000000 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)))) = N3.frac (-166604700071776899170127890901006769335157) (1585100251716899592493361790976000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (23776503775753493887400426864640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-38324677585096525639181537026051 : Int) * (23776503775753493887400426864640000000000000 : Int) = (-2499070501053493102982921051614782155352631 : Int) * 300000000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)))) = N3.frac (-2499070501053493102982921051614782155352631) (23776503775753493887400426864640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3715078714961483419906316697600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (1585100251716899592493361790976000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (118882518878767469437002134323200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2297150710058638669618024929189488353852793 : Int) * 1585100251716899592493361790976000000000000 + (-166604700071776899170127890901006769335157 : Int) * 3715078714961483419906316697600000000000000) * (118882518878767469437002134323200000000000000 : Int) = (-86004175227259704865536389551639135023426151 : Int) * 3715078714961483419906316697600000000000000 * 1585100251716899592493361790976000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) = N3.frac (-86004175227259704865536389551639135023426151) (118882518878767469437002134323200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (1857539357480741709953158348800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (23776503775753493887400426864640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (118882518878767469437002134323200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-1148575354266322526026064776509463376354951 : Int) * 23776503775753493887400426864640000000000000 + (-2499070501053493102982921051614782155352631 : Int) * 1857539357480741709953158348800000000000000) * (118882518878767469437002134323200000000000000 : Int) = (-86004175178312107180582750954679566863480019 : Int) * 1857539357480741709953158348800000000000000 * 23776503775753493887400426864640000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) = N3.frac (-86004175178312107180582750954679566863480019) (118882518878767469437002134323200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-36803099480064238853951271101309 : Int) * 7925501258584497962466808954880 - (-15759352160273525596574242448071 : Int) * 15851002517168995924933617909760) * (15851002517168995924933617909760 : Int) = (-5284395159517187660802786205167 : Int) * 15851002517168995924933617909760 * 7925501258584497962466808954880 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))) = N3.frac (-5284395159517187660802786205167) (15851002517168995924933617909760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (154794946456728475829429862400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-184015497400143605388014225900343 : Int) * 154794946456728475829429862400 - (-307799846880689150092743269701 : Int) * 79255012585844979624668089548800) * (79255012585844979624668089548800 : Int) = (-26421975797230760540529671813431 : Int) * 79255012585844979624668089548800 * 154794946456728475829429862400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))) = N3.frac (-26421975797230760540529671813431) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (7925501258584497962466808954880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-5284395159517187660802786205167 : Int) * (7925501258584497962466808954880000000000000 : Int) = (-11779860545410954310956565560102837569363 : Int) * 500000000000 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)))) = N3.frac (-11779860545410954310956565560102837569363) (7925501258584497962466808954880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (39627506292922489812334044774400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-26421975797230760540529671813431 : Int) * (39627506292922489812334044774400000000000000 : Int) = (-58899302726263016889134811125697187828859 : Int) * 500000000000 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)))) = N3.frac (-58899302726263016889134811125697187828859) (39627506292922489812334044774400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (118882518878767469437002134323200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (7925501258584497962466808954880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-86004175227259704865536389551639135023426151 : Int) * 7925501258584497962466808954880000000000000 + (-11779860545410954310956565560102837569363 : Int) * 118882518878767469437002134323200000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-21545218283860217295050184508760169396741649 : Int) * 118882518878767469437002134323200000000000000 * 7925501258584497962466808954880000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))))) = N3.frac (-21545218283860217295050184508760169396741649) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (118882518878767469437002134323200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (39627506292922489812334044774400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-86004175178312107180582750954679566863480019 : Int) * 39627506292922489812334044774400000000000000 + (-58899302726263016889134811125697187828859 : Int) * 118882518878767469437002134323200000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-21545218271622724057812538847014164606741649 : Int) * 118882518878767469437002134323200000000000000 * 39627506292922489812334044774400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))))) = N3.frac (-21545218271622724057812538847014164606741649) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-203959918370111191238226454154821 : Int) * 79255012585844979624668089548800 - (-184015497400143605388014225900343 : Int) * 79255012585844979624668089548800) * (39627506292922489812334044774400 : Int) = (-9972210484983792925106114127239 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo))) = N3.frac (-9972210484983792925106114127239) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-203959918367247416176876239548619 : Int) * 15851002517168995924933617909760 - (-36803099480064238853951271101309 : Int) * 79255012585844979624668089548800) * (39627506292922489812334044774400 : Int) = (-9972210483463110953559942021037 : Int) * 79255012585844979624668089548800 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi))) = N3.frac (-9972210483463110953559942021037) (39627506292922489812334044774400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-9972210484983792925106114127239 : Int) * (1 : Int) = (0 : Int) * 1 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (39627506292922489812334044774400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-9972210483463110953559942021037 : Int) * (1 : Int) = (0 : Int) * 1 * 39627506292922489812334044774400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-21545218283860217295050184508760169396741649 : Int) * 1 + (0 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-21545218283860217295050184508760169396741649 : Int) * 29720629719691867359250533580800000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo))))) = N3.frac (-21545218283860217295050184508760169396741649) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-21545218271622724057812538847014164606741649 : Int) * 1 + (0 : Int) * 29720629719691867359250533580800000000000000) * (29720629719691867359250533580800000000000000 : Int) = (-21545218271622724057812538847014164606741649 : Int) * 29720629719691867359250533580800000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi))))) = N3.frac (-21545218271622724057812538847014164606741649) (29720629719691867359250533580800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((1976400853257128769736920287317 : Int) * 15851002517168995924933617909760 - (5972686714655665569731127528439 : Int) * 19813753146461244906167022387200) * (79255012585844979624668089548800 : Int) = (-21957830160249812769707956492927 : Int) * 19813753146461244906167022387200 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) = N3.frac (-21957830160249812769707956492927) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (7925501258584497962466808954880 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((790560341449686874829369575547 : Int) * 79255012585844979624668089548800 - (29863433573065853432113403035993 : Int) * 7925501258584497962466808954880) * (79255012585844979624668089548800 : Int) = (-21957830158568984683819707280523 : Int) * 7925501258584497962466808954880 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) = N3.frac (-21957830158568984683819707280523) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (15851002517168995924933617909760 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (4953438286615311226541755596800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-12530175982120184543563425307543 : Int) * 15851002517168995924933617909760 - (3085781916346162336567399319621 : Int) * 79255012585844979624668089548800) * (4953438286615311226541755596800 : Int) = (-1747442847740687264150026369103 : Int) * 79255012585844979624668089548800 * 15851002517168995924933617909760 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo))) = N3.frac (-1747442847740687264150026369103) (4953438286615311226541755596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-12530175981942595661821295701341 : Int) * 79255012585844979624668089548800 - (15428909581553222801094866991903 : Int) * 79255012585844979624668089548800) * (19813753146461244906167022387200 : Int) = (-6989771390873954615729040673311 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi))) = N3.frac (-6989771390873954615729040673311) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (4953438286615311226541755596800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-21957830160249812769707956492927 : Int) * 4953438286615311226541755596800 + (-1747442847740687264150026369103 : Int) * 79255012585844979624668089548800) * (3170200503433799184986723581952 : Int) = (-1996676628964032359844335135943 : Int) * 79255012585844979624668089548800 * 4953438286615311226541755596800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) = N3.frac (-1996676628964032359844335135943) (3170200503433799184986723581952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-21957830158568984683819707280523 : Int) * 19813753146461244906167022387200 + (-6989771390873954615729040673311 : Int) * 79255012585844979624668089548800) * (79255012585844979624668089548800 : Int) = (-49916915722064803146735869973767 : Int) * 79255012585844979624668089548800 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) = N3.frac (-49916915722064803146735869973767) (79255012585844979624668089548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (472396687184840319303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-348855348001050000 : Int) * (157148464642155793327314923 : Int) * (472396687184840319303680000000000000000 : Int) = (-1096441646411399212785815779035037693383 : Int) * 360410070178863769 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-1096441646411399212785815779035037693383) (472396687184840319303680000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (3779173497478722554429440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-348855348001050000 : Int) * (1257187716482548928405104471 : Int) * (3779173497478722554429440000000000000000 : Int) = (-8771533166723299788961929631637725353891 : Int) * 360410070178863769 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-8771533166723299788961929631637725353891) (3779173497478722554429440000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-56294017462267324230556451898369 : Int) * 79255012585844979624668089548800 - (-12530175981942595661821295701341 : Int) * 79255012585844979624668089548800) * (19813753146461244906167022387200 : Int) = (-10940960370081182142183789049257 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo))) = N3.frac (-10940960370081182142183789049257) (19813753146461244906167022387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (4953438286615311226541755596800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-56294017420610834471489477292167 : Int) * 79255012585844979624668089548800 - (-12530175982120184543563425307543 : Int) * 79255012585844979624668089548800) * (4953438286615311226541755596800 : Int) = (-2735240089905665620495378249039 : Int) * 79255012585844979624668089548800 * 79255012585844979624668089548800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi))) = N3.frac (-2735240089905665620495378249039) (4953438286615311226541755596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (472396687184840319303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (19813753146461244906167022387200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (120933551919319121741742080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-1096441646411399212785815779035037693383 : Int) * 19813753146461244906167022387200 + (-10940960370081182142183789049257 : Int) * 472396687184840319303680000000000000000) * (120933551919319121741742080000000000000000 : Int) = (-347467384052614476196458567516813643646673 : Int) * 472396687184840319303680000000000000000 * 19813753146461244906167022387200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) = N3.frac (-347467384052614476196458567516813643646673) (120933551919319121741742080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (3779173497478722554429440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (4953438286615311226541755596800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (30233387979829780435435520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-8771533166723299788961929631637725353891 : Int) * 4953438286615311226541755596800 + (-2735240089905665620495378249039 : Int) * 3779173497478722554429440000000000000000) * (30233387979829780435435520000000000000000 : Int) = (-86866845960652033202414298436396480565503 : Int) * 3779173497478722554429440000000000000000 * 4953438286615311226541755596800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) = N3.frac (-86866845960652033202414298436396480565503) (30233387979829780435435520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (120933551919319121741742080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (120933551919319121741742080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-347467384052614476196458567516813643646673 : Int) * 1 + (0 : Int) * 120933551919319121741742080000000000000000) * (120933551919319121741742080000000000000000 : Int) = (-347467384052614476196458567516813643646673 : Int) * 120933551919319121741742080000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat)) = N3.frac (-347467384052614476196458567516813643646673) (120933551919319121741742080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (30233387979829780435435520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (30233387979829780435435520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-86866845960652033202414298436396480565503 : Int) * 1 + (0 : Int) * 30233387979829780435435520000000000000000) * (30233387979829780435435520000000000000000 : Int) = (-86866845960652033202414298436396480565503 : Int) * 30233387979829780435435520000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat)) = N3.frac (-86866845960652033202414298436396480565503) (30233387979829780435435520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (3170200503433799184986723581952 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (30233387979829780435435520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (483734207677276486966968320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-1996676628964032359844335135943 : Int) * 30233387979829780435435520000000000000000 - (-86866845960652033202414298436396480565503 : Int) * 3170200503433799184986723581952) * (483734207677276486966968320000000000000000 : Int) = (1085200860296575054455740723233228698813673 : Int) * 3170200503433799184986723581952 * 30233387979829780435435520000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat))) = N3.frac (1085200860296575054455740723233228698813673) (483734207677276486966968320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (79255012585844979624668089548800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (120933551919319121741742080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (483734207677276486966968320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-49916915722064803146735869973767 : Int) * 120933551919319121741742080000000000000000 - (-347467384052614476196458567516813643646673 : Int) * 79255012585844979624668089548800) * (483734207677276486966968320000000000000000 : Int) = (1085200861149027221517182719934399349977317 : Int) * 79255012585844979624668089548800 * 120933551919319121741742080000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat))) = N3.frac (1085200861149027221517182719934399349977317) (483734207677276486966968320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (9906876573230622453083511193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (4953438286615311226541755596800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-257012198082098397323820904493355632312671 : Int) * (4953438286615311226541755596800000000000000 : Int) = (-257012198082098397323820904493355632312671 : Int) * 1 * 9906876573230622453083511193600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo)))))) = N3.frac (-257012198082098397323820904493355632312671) (4953438286615311226541755596800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (14860314859845933679625266790400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-771036587544383033943662224346633279467421 : Int) * (14860314859845933679625266790400000000000000 : Int) = (-771036587544383033943662224346633279467421 : Int) * 1 * 29720629719691867359250533580800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi)))))) = N3.frac (-771036587544383033943662224346633279467421) (14860314859845933679625266790400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (483734207677276486966968320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (14860314859845933679625266790400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (371507871496148341990631669760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((1085200860296575054455740723233228698813673 : Int) * 14860314859845933679625266790400000000000000 - (-771036587544383033943662224346633279467421 : Int) * 483734207677276486966968320000000000000000) * (371507871496148341990631669760000000000000000 : Int) = (852710175396379217670600431051785472675586389 : Int) * 483734207677276486966968320000000000000000 * 14860314859845933679625266790400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))))))) = N3.frac (852710175396379217670600431051785472675586389) (371507871496148341990631669760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (483734207677276486966968320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (4953438286615311226541755596800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (123835957165382780663543889920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1085200861149027221517182719934399349977317 : Int) * 4953438286615311226541755596800000000000000 - (-257012198082098397323820904493355632312671 : Int) * 483734207677276486966968320000000000000000) * (123835957165382780663543889920000000000000000 : Int) = (284236725406203428641494298915540124402009927 : Int) * 483734207677276486966968320000000000000000 * 4953438286615311226541755596800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))))))) = N3.frac (284236725406203428641494298915540124402009927) (123835957165382780663543889920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (371507871496148341990631669760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((852710175396379217670600431051785472675586389 : Int) * 29720629719691867359250533580800000000000000 - (-21545218271622724057812538847014164606741649 : Int) * 371507871496148341990631669760000000000000000) * (743015742992296683981263339520000000000000000 : Int) = (2244050807583326536786514333278925060519714003 : Int) * 371507871496148341990631669760000000000000000 * 29720629719691867359250533580800000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)))))) = N3.frac (2244050807583326536786514333278925060519714003) (743015742992296683981263339520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (123835957165382780663543889920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (29720629719691867359250533580800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((284236725406203428641494298915540124402009927 : Int) * 29720629719691867359250533580800000000000000 - (-21545218283860217295050184508760169396741649 : Int) * 123835957165382780663543889920000000000000000) * (743015742992296683981263339520000000000000000 : Int) = (2244050809533726004225220406212244981330600787 : Int) * 123835957165382780663543889920000000000000000 * 29720629719691867359250533580800000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)))))) = N3.frac (2244050809533726004225220406212244981330600787) (743015742992296683981263339520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (17183460807 : Int) * (68719476736 : Int) = (17183460807 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G022082FS48.d.lo) = N3.frac (17183460807) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (137467687307 : Int) * (549755813888 : Int) = (137467687307 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G022082FS48.d.hi) = N3.frac (137467687307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((2244050807583326536786514333278925060519714003 : Int) * 549755813888 - (137467687307 : Int) * 743015742992296683981263339520000000000000000) * (743015742992296683981263339520000000000000000 : Int) = (2058258036972169148696101282967675060519714003 : Int) * 743015742992296683981263339520000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G022082FS48.d.hi)) = N3.frac (2058258036972169148696101282967675060519714003) (743015742992296683981263339520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((2244050809533726004225220406212244981330600787 : Int) * 68719476736 - (17183460807 : Int) * 743015742992296683981263339520000000000000000) * (743015742992296683981263339520000000000000000 : Int) = (2058258040072727252593106358722244981330600787 : Int) * 743015742992296683981263339520000000000000000 * 68719476736 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G022082FS48.d.lo)) = N3.frac (2058258040072727252593106358722244981330600787) (743015742992296683981263339520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G022082D.lo = N3.frac (2058258036972169148696101282967675060519714003) (743015742992296683981263339520000000000000000) := by simp only [q11EdgeS005G022082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G022082D.hi = N3.frac (2058258040072727252593106358722244981330600787) (743015742992296683981263339520000000000000000) := by simp only [q11EdgeS005G022082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (2058258036972169148696101282967675060519714003 : Int) * 743015742992296683981263339520000000000000000 = (2058258036972169148696101282967675060519714003 : Int) * 743015742992296683981263339520000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.lo)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G022082FS48.d.hi)) = q11EdgeS005G022082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (743015742992296683981263339520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (2058258040072727252593106358722244981330600787 : Int) * 743015742992296683981263339520000000000000000 = (2058258040072727252593106358722244981330600787 : Int) * 743015742992296683981263339520000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E2.l.hi) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E2.a.hi)))) - (((q11EdgeS005G022082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * q11EdgeS005G022082E0.l.lo) + (q11EdgeS005G022082Yp * q11EdgeS005G022082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 0 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 5 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 6 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 7 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082PE.getD 8 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 0 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 1 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 2 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 4 dflt).l.hi) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G022082Xp * (q11EdgeS005G022082FE.getD 3 dflt).l.lo) + (q11EdgeS005G022082Yp * (q11EdgeS005G022082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G022082FS48.d.lo)) = q11EdgeS005G022082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G022082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S = q11EdgeS005G022082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S q11EdgeS005G022082X q11EdgeS005G022082Y q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 q11EdgeS005G022082W
    q11EdgeS005G022082X_exact q11EdgeS005G022082Y_exact q11EdgeS005G022082PE_exact q11EdgeS005G022082FE_exact q11EdgeS005G022082E0_exact q11EdgeS005G022082E2_exact q11LiteralS005G022082FS48_exact q11EdgeS005G022082WCore_exact
theorem q11EdgeS005G022082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S = (q11EdgeS005G022082W, q11EdgeS005G022082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S q11EdgeS005G022082X q11EdgeS005G022082Y q11EdgeS005G022082Xp q11EdgeS005G022082Yp q11EdgeS005G022082PE q11EdgeS005G022082FE q11EdgeS005G022082E0 q11EdgeS005G022082E2 q11LiteralS005G022082FS48 q11EdgeS005G022082W q11EdgeS005G022082D
    q11EdgeS005G022082X_exact q11EdgeS005G022082Y_exact q11EdgeS005G022082Xp_exact q11EdgeS005G022082Yp_exact q11EdgeS005G022082PE_exact q11EdgeS005G022082FE_exact q11EdgeS005G022082E0_exact q11EdgeS005G022082E2_exact q11LiteralS005G022082FS48_exact q11EdgeS005G022082WCore_exact q11EdgeS005G022082DCore_exact
def q11EdgeS005G022082TAtanMagnitude : Rat := ((545811387 : Rat) / 250000000)
def q11EdgeS005G022082TAtanReduced : Rat := ((250000000 : Rat) / 545811387)
def q11EdgeS005G022082TAtanRatio : Rat := ((-45811387 : Rat) / 1341622774)
def q11EdgeS005G022082TAtanDown : Rat := ((-18772099605 : Rat) / 549755813888)
def q11EdgeS005G022082TAtanUp : Rat := ((-37544199209 : Rat) / 1099511627776)
def q11EdgeS005G022082TAtanIndex : Nat := 2
theorem q11EdgeS005G022082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G022082T = q11EdgeS005G022082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G022082T = N3.frac (545811387) (250000000) := by simp only [q11LiteralS005G022082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 250000000 ≤ (545811387 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G022082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082TAtanMagnitude = N3.frac (545811387) (250000000) := by simp only [q11EdgeS005G022082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (545811387 : Int) * 250000000 = (545811387 : Int) * 250000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G022082T = q11EdgeS005G022082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G022082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082TAtanMagnitude = q11EdgeS005G022082TAtanReduced := by
  have hBridge1 : q11EdgeS005G022082TAtanMagnitude = N3.frac (545811387) (250000000) := by simp only [q11EdgeS005G022082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G022082TAtanReduced = N3.frac (250000000) (545811387) := by simp only [q11EdgeS005G022082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (250000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 250000000 < (545811387 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G022082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 250000000 * (545811387 : Int) = (250000000 : Int) * 1 * (545811387 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G022082TAtanMagnitude) = N3.frac (250000000) (545811387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G022082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G022082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G022082TAtanMagnitude) = N3.frac (250000000) (545811387) := hBridge14.trans hBridge13
  have hInt16 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (250000000 : Int) * 545811387 = (250000000 : Int) * 545811387 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G022082TAtanMagnitude) = q11EdgeS005G022082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G022082TAtanIndex_exact : atIdx q11EdgeS005G022082TAtanReduced = q11EdgeS005G022082TAtanIndex := by
  have hBridge1 : q11EdgeS005G022082TAtanReduced = N3.frac (250000000) (545811387) := by simp only [q11EdgeS005G022082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (545811387 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 545811387 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (545811387 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 545811387 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (545811387 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (250000000 : Int) * 8 < (5 : Int) * 545811387 := by decide +kernel
  have hBridge37 : q11EdgeS005G022082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G022082TAtanIndex]
theorem q11EdgeS005G022082TAtanRatio_exact : (q11EdgeS005G022082TAtanReduced - (q11EdgeS005G022082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082TAtanReduced * ((q11EdgeS005G022082TAtanIndex : Rat) / 4)) = q11EdgeS005G022082TAtanRatio := by
  have hBridge1 : q11EdgeS005G022082TAtanReduced = N3.frac (250000000) (545811387) := by simp only [q11EdgeS005G022082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G022082TAtanRatio = N3.frac (-45811387) (1341622774) := by simp only [q11EdgeS005G022082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G022082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G022082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1091622774 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((250000000 : Int) * 2 - (1 : Int) * 545811387) * (1091622774 : Int) = (-45811387 : Int) * 545811387 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G022082TAtanReduced - ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-45811387) (1091622774) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (250000000 : Int) * (1 : Int) * (545811387 : Int) = (125000000 : Int) * 545811387 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G022082TAtanReduced * ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (125000000) (545811387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 545811387 + (125000000 : Int) * 1) * (545811387 : Int) = (670811387 : Int) * 1 * 545811387 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G022082TAtanReduced * ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (670811387) (545811387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1091622774 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (545811387 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1341622774 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (670811387 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-45811387 : Int) * 545811387 * (1341622774 : Int) = (-45811387 : Int) * 1091622774 * (670811387 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G022082TAtanReduced - ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082TAtanReduced * ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-45811387) (1341622774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1341622774 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1341622774 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-45811387 : Int) * 1341622774 = (-45811387 : Int) * 1341622774 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082TAtanReduced - ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082TAtanReduced * ((q11EdgeS005G022082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082TAtanDown_exact : rdn q11EdgeS005G022082TAtanRatio = q11EdgeS005G022082TAtanDown := by
  have hBridge1 : q11EdgeS005G022082TAtanRatio = N3.frac (-45811387) (1341622774) := by simp only [q11EdgeS005G022082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1341622774 : Nat) := by decide +kernel
  have hInt3 : (-37544199210 : Int) * 1341622774 ≤ (-45811387 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-45811387 : Int) * 1099511627776 < ((-37544199210 : Int)+1) * 1341622774 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G022082TAtanRatio * (1099511627776 : Rat)⌋ = (-37544199210 : Int) := N3.floor_mul (-37544199210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G022082TAtanRatio) = N3.frac (-37544199210) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-37544199210 : Int) * 549755813888 = (-18772099605 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G022082TAtanRatio) = q11EdgeS005G022082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G022082TAtanUp_exact : rup q11EdgeS005G022082TAtanRatio = q11EdgeS005G022082TAtanUp := by
  have hBridge1 : q11EdgeS005G022082TAtanRatio = N3.frac (-45811387) (1341622774) := by simp only [q11EdgeS005G022082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G022082TAtanRatio) = N3.frac (45811387) (1341622774) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-45811387) (1341622774))
  have hInt3 : 0 < (1341622774 : Nat) := by decide +kernel
  have hInt4 : (37544199209 : Int) * 1341622774 ≤ (45811387 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (45811387 : Int) * 1099511627776 < ((37544199209 : Int)+1) * 1341622774 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G022082TAtanRatio) * (1099511627776 : Rat)⌋ = (37544199209 : Int) := N3.floor_mul (37544199209 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G022082TAtanRatio) = N3.frac (-37544199209) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082TAtanUp = N3.frac (-37544199209) (1099511627776) := by simp only [q11EdgeS005G022082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-37544199209 : Int) * 1099511627776 = (-37544199209 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G022082TAtanRatio) = q11EdgeS005G022082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G022082TAtanH0 : Rat := ((27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039 : Rat) / (11 * 2 ^ 390))
def q11EdgeS005G022082TAtanH1 : Rat := ((91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171 : Rat) / (33 * 2 ^ 312))
def q11EdgeS005G022082TAtanH2 : Rat := ((303424156258596507364074202407061108158719033346275664577769417254134899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G022082TAtanH3 : Rat := ((1003872045205022862228734093267869453761945574871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G022082TAtanH4 : Rat := ((3321374478428009860037759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G022082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082TAtanP1 : Rat := ((352391723580041156025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G022082TAtanP2 : Rat := ((124179926847712134101570904832818393800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G022082TAtanP3 : Rat := ((43759978455908705867906508551400913145228002725873218367515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G022082TAtanP4 : Rat := ((15420654231903136882686165194824594013796378902417829513401431082652901432250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G022082TAtanP5 : Rat := ((5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G022082TAtanP6 : Rat := ((1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G022082TAtanH6_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 6 0 = q11EdgeS005G022082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G022082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G022082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G022082TAtanH5_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 5 1 = q11EdgeS005G022082TAtanH5 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-352391723580041156025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH6)) = q11EdgeS005G022082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 5 0 q11EdgeS005G022082TAtanH6 q11EdgeS005G022082TAtanH5
    q11EdgeS005G022082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e33acc88ffd44735 : q11EdgeS005G022082TAtanH4 = N3.frac (3321374478428009860037759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanH4_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 4 2 = q11EdgeS005G022082TAtanH4 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-352391723580041156025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-352391723580041156025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH5) = N3.frac (-352391723580041156025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-352391723580041156025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321374478428009860037759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH5)) = N3.frac (3321374478428009860037759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH4 = N3.frac (3321374478428009860037759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e33acc88ffd44735
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3321374478428009860037759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321374478428009860037759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH5)) = q11EdgeS005G022082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 4 1 q11EdgeS005G022082TAtanH5 q11EdgeS005G022082TAtanH4
    q11EdgeS005G022082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_51e342579107bea2 : q11EdgeS005G022082TAtanH3 = N3.frac (1003872045205022862228734093267869453761945574871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanH3_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 3 3 = q11EdgeS005G022082TAtanH3 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH4 = N3.frac (3321374478428009860037759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e33acc88ffd44735
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-352391723580041156025 : Int) * (3321374478428009860037759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-130047208567556290899889889225017464501149775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH4) = N3.frac (-130047208567556290899889889225017464501149775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-130047208567556290899889889225017464501149775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003872045205022862228734093267869453761945574871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH4)) = N3.frac (1003872045205022862228734093267869453761945574871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH3 = N3.frac (1003872045205022862228734093267869453761945574871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51e342579107bea2
  have hInt23 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (1003872045205022862228734093267869453761945574871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003872045205022862228734093267869453761945574871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH4)) = q11EdgeS005G022082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 3 2 q11EdgeS005G022082TAtanH4 q11EdgeS005G022082TAtanH3
    q11EdgeS005G022082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_9867acebc1bfa5ac : q11EdgeS005G022082TAtanH2 = N3.frac (303424156258596507364074202407061108158719033346275664577769417254134899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanH2_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 2 4 = q11EdgeS005G022082TAtanH2 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH3 = N3.frac (1003872045205022862228734093267869453761945574871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51e342579107bea2
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-352391723580041156025 : Int) * (1003872045205022862228734093267869453761945574871 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-50536600037659856611011106625602349825952285844268769876329718606825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH3) = N3.frac (-50536600037659856611011106625602349825952285844268769876329718606825) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-50536600037659856611011106625602349825952285844268769876329718606825 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303424156258596507364074202407061108158719033346275664577769417254134899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH3)) = N3.frac (303424156258596507364074202407061108158719033346275664577769417254134899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH2 = N3.frac (303424156258596507364074202407061108158719033346275664577769417254134899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9867acebc1bfa5ac
  have hInt23 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt25 : (303424156258596507364074202407061108158719033346275664577769417254134899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303424156258596507364074202407061108158719033346275664577769417254134899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH3)) = q11EdgeS005G022082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 2 3 q11EdgeS005G022082TAtanH3 q11EdgeS005G022082TAtanH2
    q11EdgeS005G022082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b005c9bc4c3bd0a4 : q11EdgeS005G022082TAtanH1 = N3.frac (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171) (((33 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanH1_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 1 5 = q11EdgeS005G022082TAtanH1 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH2 = N3.frac (303424156258596507364074202407061108158719033346275664577769417254134899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9867acebc1bfa5ac
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-352391723580041156025 : Int) * (303424156258596507364074202407061108158719033346275664577769417254134899 : Int) * (((11 * 2 ^ 312 : Nat) : Int) : Int) = (-21384832279957311030790970692312007437682384086597896871774898610581008446603993005451323295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH2) = N3.frac (-21384832279957311030790970692312007437682384086597896871774898610581008446603993005451323295) (((11 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 312 : Nat) : Int) + (-21384832279957311030790970692312007437682384086597896871774898610581008446603993005451323295 : Int) * 3) * (((33 * 2 ^ 312 : Nat) : Int) : Int) = (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171 : Int) * 3 * ((11 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH2)) = N3.frac (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171) (((33 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH1 = N3.frac (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b005c9bc4c3bd0a4
  have hInt23 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt24 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt25 : (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171 : Int) * ((33 * 2 ^ 312 : Nat) : Int) = (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171 : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH2)) = q11EdgeS005G022082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 1 4 q11EdgeS005G022082TAtanH2 q11EdgeS005G022082TAtanH1
    q11EdgeS005G022082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_2480e22b8e5f3495 : q11EdgeS005G022082TAtanH0 = N3.frac (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039) (((11 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanH0_exact : hsum (-q11EdgeS005G022082TAtanDown ^ 2) 0 6 = q11EdgeS005G022082TAtanH0 := by
  have hBridge1 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (-352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082TAtanH1 = N3.frac (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b005c9bc4c3bd0a4
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt13 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-352391723580041156025 : Int) * (91716538452886733169818716024896006402021912792752630018046619390279260816797086654782798203171 : Int) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (-10773383022069292405459151547956058424863134922209477466176980352930865297959425266472228110223015706228199886918425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH1) = N3.frac (-10773383022069292405459151547956058424863134922209477466176980352930865297959425266472228110223015706228199886918425) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 390 : Nat) : Int) + (-10773383022069292405459151547956058424863134922209477466176980352930865297959425266472228110223015706228199886918425 : Int) * 1) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039 : Int) * 1 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH1)) = N3.frac (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082TAtanH0 = N3.frac (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2480e22b8e5f3495
  have hInt23 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt24 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt25 : (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) = (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G022082TAtanDown ^ 2)) * q11EdgeS005G022082TAtanH1)) = q11EdgeS005G022082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G022082TAtanDown ^ 2) 0 5 q11EdgeS005G022082TAtanH1 q11EdgeS005G022082TAtanH0
    q11EdgeS005G022082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G022082TAtanP0_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G022082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_823b03275bc26db6 : q11EdgeS005G022082TAtanP1 = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP1_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082TAtanP1 := by
  have hBridge1 : q11EdgeS005G022082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP0 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP1 = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_823b03275bc26db6
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352391723580041156025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (352391723580041156025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP0 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 0 q11EdgeS005G022082TAtanP0 q11EdgeS005G022082TAtanP1 q11EdgeS005G022082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_ffe96ce206f28846 : q11EdgeS005G022082TAtanP2 = N3.frac (124179926847712134101570904832818393800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP2_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082TAtanP2 := by
  have hBridge1 : q11EdgeS005G022082TAtanP1 = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_823b03275bc26db6
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (352391723580041156025 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (124179926847712134101570904832818393800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP1 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (124179926847712134101570904832818393800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP2 = N3.frac (124179926847712134101570904832818393800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffe96ce206f28846
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124179926847712134101570904832818393800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (124179926847712134101570904832818393800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP1 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 1 q11EdgeS005G022082TAtanP1 q11EdgeS005G022082TAtanP2 q11EdgeS005G022082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_55ef98145f018fa3 : q11EdgeS005G022082TAtanP3 = N3.frac (43759978455908705867906508551400913145228002725873218367515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP3_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082TAtanP3 := by
  have hBridge1 : q11EdgeS005G022082TAtanP2 = N3.frac (124179926847712134101570904832818393800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffe96ce206f28846
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (124179926847712134101570904832818393800625 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43759978455908705867906508551400913145228002725873218367515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP2 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (43759978455908705867906508551400913145228002725873218367515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP3 = N3.frac (43759978455908705867906508551400913145228002725873218367515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55ef98145f018fa3
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43759978455908705867906508551400913145228002725873218367515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43759978455908705867906508551400913145228002725873218367515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP2 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 2 q11EdgeS005G022082TAtanP2 q11EdgeS005G022082TAtanP3 q11EdgeS005G022082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f47dde5759df9f4 : q11EdgeS005G022082TAtanP4 = N3.frac (15420654231903136882686165194824594013796378902417829513401431082652901432250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP4_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082TAtanP4 := by
  have hBridge1 : q11EdgeS005G022082TAtanP3 = N3.frac (43759978455908705867906508551400913145228002725873218367515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55ef98145f018fa3
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (43759978455908705867906508551400913145228002725873218367515625 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15420654231903136882686165194824594013796378902417829513401431082652901432250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP3 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (15420654231903136882686165194824594013796378902417829513401431082652901432250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP4 = N3.frac (15420654231903136882686165194824594013796378902417829513401431082652901432250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f47dde5759df9f4
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15420654231903136882686165194824594013796378902417829513401431082652901432250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15420654231903136882686165194824594013796378902417829513401431082652901432250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP3 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 3 q11EdgeS005G022082TAtanP3 q11EdgeS005G022082TAtanP4 q11EdgeS005G022082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_e362c25032d04780 : q11EdgeS005G022082TAtanP5 = N3.frac (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP5_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082TAtanP5 := by
  have hBridge1 : q11EdgeS005G022082TAtanP4 = N3.frac (15420654231903136882686165194824594013796378902417829513401431082652901432250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f47dde5759df9f4
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (15420654231903136882686165194824594013796378902417829513401431082652901432250390625 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP4 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP5 = N3.frac (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e362c25032d04780
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP4 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 4 q11EdgeS005G022082TAtanP4 q11EdgeS005G022082TAtanP5 q11EdgeS005G022082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5566258a16959c9 : q11EdgeS005G022082TAtanP6 = N3.frac (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanP6_exact : (q11EdgeS005G022082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082TAtanP6 := by
  have hBridge1 : q11EdgeS005G022082TAtanP5 = N3.frac (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e362c25032d04780
  have hBridge2 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-18772099605 : Int) * (-18772099605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352391723580041156025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G022082TAtanDown ^ 2) = (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanDown) := pow_two q11EdgeS005G022082TAtanDown
  have hBridge9 : (q11EdgeS005G022082TAtanDown ^ 2) = N3.frac (352391723580041156025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5434110923512202082529530574523967434177368591447614225665140388406540661731239190349691670382822265625 : Int) * (352391723580041156025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G022082TAtanP5 * (q11EdgeS005G022082TAtanDown ^ 2)) = N3.frac (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G022082TAtanP6 = N3.frac (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5566258a16959c9
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082TAtanP5 * (q11EdgeS005G022082TAtanDown ^ 2)) = q11EdgeS005G022082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082TAtanDown ^ 2) 5 q11EdgeS005G022082TAtanP5 q11EdgeS005G022082TAtanP6 q11EdgeS005G022082TAtanP5_exact hBridge19
def q11EdgeS005G022082TAtanSeries : QI := ⟨((-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215 : Rat) / (143 * 2 ^ 507)), ((-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS005G022082TAtanShifted : QI := ⟨((12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053 : Rat) / (68187713623046875 * 2 ^ 507)), ((2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS005G022082TAtanPositive : QI := ⟨((6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Rat) / (13637542724609375 * 2 ^ 507)), ((32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G022082TAtanValue : QI := ⟨((627426253271 : Rat) / 549755813888), ((78428281659 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_413c89e5221ae075 : q11EdgeS005G022082TAtanSeries.lo = N3.frac (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_ba289cc5d27fc6fc : q11EdgeS005G022082TAtanSeries.hi = N3.frac (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G022082TAtanSeries_exact : atser q11EdgeS005G022082TAtanRatio = q11EdgeS005G022082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G022082TAtanRatio q11EdgeS005G022082TAtanDown q11EdgeS005G022082TAtanUp q11EdgeS005G022082TAtanH0 q11EdgeS005G022082TAtanP6 q11EdgeS005G022082TAtanSeries
    q11EdgeS005G022082TAtanDown_exact q11EdgeS005G022082TAtanUp_exact q11EdgeS005G022082TAtanH0_exact q11EdgeS005G022082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G022082TAtanSeries.lo = N3.frac (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_413c89e5221ae075
      have hBridge3 : q11EdgeS005G022082TAtanSeries.hi = N3.frac (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba289cc5d27fc6fc
      have hBridge4 : q11EdgeS005G022082TAtanDown = N3.frac (-18772099605) (549755813888) := by simp only [q11EdgeS005G022082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G022082TAtanUp = N3.frac (-37544199209) (1099511627776) := by simp only [q11EdgeS005G022082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G022082TAtanH0 = N3.frac (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2480e22b8e5f3495
      have hBridge7 : q11EdgeS005G022082TAtanP6 = N3.frac (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5566258a16959c9
      have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-18772099605 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
      have hBridge11 : q11EdgeS005G022082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G022082TAtanDown) = N3.frac (18772099605) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18772099605) (549755813888))
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
      have hInt15 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
      have hInt16 : (-18772099605 : Int) * (27728238979239644073038985078953148060351273311485464976769421576236057261836076845169171215328757595421637905289080039 : Int) * (((11 * 2 ^ 429 : Nat) : Int) : Int) = (-520517263989530125703835722950217284517226653891783339053654592947339367911670399719949845129450340402155278730330166810925284595 : Int) * 549755813888 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) = N3.frac (-520517263989530125703835722950217284517226653891783339053654592947339367911670399719949845129450340402155278730330166810925284595) (((11 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (18772099605 : Int) * (1914935714461594085428867526681522159573116490136001813897249726190513343692278894314209278071170988277522903130234619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) = N3.frac (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
      have hInt34 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt36 : ((-520517263989530125703835722950217284517226653891783339053654592947339367911670399719949845129450340402155278730330166810925284595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) - (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
      have hInt39 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt41 : ((-520517263989530125703835722950217284517226653891783339053654592947339367911670399719949845129450340402155278730330166810925284595 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (35947363969044883118749580353215529092521247033101026046939845095607293693873057873505604734767164070931947320229530557527052001953125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (-2045116969974347785445202639949653219663077997278754345755712107708933168458496464112527741841210755895003701752306959340921867097225440962140609967031465 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) + (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2045116969974347785445202639949653219663077997278754345755712107708933168458496464112527741841210755895003701752306959340921867097225440962140609967031465) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-37544199209 : Int) * 549755813888 - (-18772099605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge47 : (q11EdgeS005G022082TAtanUp - q11EdgeS005G022082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt51 : ((-2045116969974347785445202639949653219663077997278754345755712107708933168458496464112527741841210755895003701752306959340921867097225440962140609967031465 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 507 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761 : Int) * ((143 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) + (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G022082TAtanUp - q11EdgeS005G022082TAtanDown)) = N3.frac (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt54 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt55 : (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) - (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G022082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt58 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt59 : (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G022082TAtanDown * q11EdgeS005G022082TAtanH0) + (((-q11EdgeS005G022082TAtanDown) * q11EdgeS005G022082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G022082TAtanUp - q11EdgeS005G022082TAtanDown)) = q11EdgeS005G022082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_693e205807214561 : q11EdgeS005G022082TAtanShifted.lo = N3.frac (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_0b95ddbcbf201287 : q11EdgeS005G022082TAtanShifted.hi = N3.frac (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G022082TAtanShifted_exact : atanS q11EdgeS005G022082TAtanReduced = q11EdgeS005G022082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G022082TAtanReduced q11EdgeS005G022082TAtanRatio q11EdgeS005G022082TAtanIndex q11EdgeS005G022082TAtanSeries q11EdgeS005G022082TAtanShifted
    q11EdgeS005G022082TAtanIndex_exact q11EdgeS005G022082TAtanRatio_exact q11EdgeS005G022082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G022082TAtanShifted.lo = N3.frac (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_693e205807214561
      have hBridge3 : q11EdgeS005G022082TAtanShifted.hi = N3.frac (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b95ddbcbf201287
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
      have hBridge22 : q11EdgeS005G022082TAtanSeries.lo = N3.frac (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_413c89e5221ae075
      have hBridge23 : q11EdgeS005G022082TAtanSeries.hi = N3.frac (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba289cc5d27fc6fc
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt27 : ((231823804500403058107 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (-2045116969974347786236044647268640648275568765049495985791179542437155741491173056215888203106418029112127005917184568901424708142275113227735754010000215 : Int) * 500000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053 : Int) * 500000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G022082TAtanSeries.lo) = N3.frac (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
      have hInt31 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
      have hInt32 : ((92729521800161223243 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (-2045116969919854372030262834152830904738709981931824470950891444308925911961129745527172946470458342230687374619023847628231297386037811503871783697646761 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111 : Int) * 200000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G022082TAtanSeries.hi) = N3.frac (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt35 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt36 : (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G022082TAtanSeries.lo) = q11EdgeS005G022082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
      have hInt39 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
      have hInt40 : (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G022082TAtanSeries.hi) = q11EdgeS005G022082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G022082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_8be4a16bb69d2ffa : q11EdgeS005G022082TAtanPositive.lo = N3.frac (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6408814487e05d76 : q11EdgeS005G022082TAtanPositive.hi = N3.frac (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082TAtanPositive_exact : atanP q11EdgeS005G022082TAtanMagnitude = q11EdgeS005G022082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082TAtanMagnitude q11EdgeS005G022082TAtanReduced q11EdgeS005G022082TAtanShifted q11EdgeS005G022082TAtanPositive q11EdgeS005G022082TAtanReduced_exact q11EdgeS005G022082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G022082TAtanMagnitude = N3.frac (545811387) (250000000) := by simp only [q11EdgeS005G022082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082TAtanShifted.lo = N3.frac (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_693e205807214561
  have hBridge3 : q11EdgeS005G022082TAtanShifted.hi = N3.frac (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b95ddbcbf201287
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 250000000 < (545811387 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) - (2454267393472597197727149218123206012482339479374220834361184755165227718749351649604611393568236321344441307292044757836413059417076182945494919570707959155789911283111 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082TAtanShifted.hi) = N3.frac (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (12271336967337001503836505046188758827744119554478943808740937778559845026357868231519557512558326167567570626870411476595431976933809564027278959685124087125285861381053 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082TAtanShifted.lo) = N3.frac (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082TAtanPositive.lo = N3.frac (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8be4a16bb69d2ffa
  have hBridge46 : q11EdgeS005G022082TAtanPositive.hi = N3.frac (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6408814487e05d76
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082TAtanShifted.hi) = q11EdgeS005G022082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082TAtanShifted.lo) = q11EdgeS005G022082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082TAtanValue_exact : atanI q11LiteralS005G022082T = q11EdgeS005G022082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G022082T q11EdgeS005G022082TAtanMagnitude q11EdgeS005G022082TAtanPositive q11EdgeS005G022082TAtanValue q11EdgeS005G022082TAtanMagnitude_exact q11EdgeS005G022082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G022082T = N3.frac (545811387) (250000000) := by simp only [q11LiteralS005G022082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082TAtanPositive.lo = N3.frac (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8be4a16bb69d2ffa
  have hBridge3 : q11EdgeS005G022082TAtanPositive.hi = N3.frac (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6408814487e05d76
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 250000000 ≤ (545811387 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G022082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt10 : (1254852506542 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 826413837418280427340731542020030292533158945479510348112935809155950929804354633237822615660849587035536086969646756537285834300399060028642785967273548475634712313856 rfl
  have hInt11 : (6521339074494795275755679026182271440134783231877920843887738827529703904121083948659512315082823695197704660124037945540566888290223271189822452382810356872036275989081 : Int) * 1099511627776 < ((1254852506542 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4887634709080111752980144027393381313509075094854452846419665089742329500931344357830385675386566116975411127754975926010542140382970217395990752183126451524365287686143 rfl
  have hBridge12 : (rdn q11EdgeS005G022082TAtanPositive.lo) = N3.frac (1254852506542) 1099511627776 := root129_rdn_cert (1254852506542 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : ((1254852506544 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4132069790200261026506959017028779455231119871662317760089628736270088505106696325368148505840388323173928857561794834077930182553563482663434102354400263139028570734591 rfl
  have hInt15 : (32606695372499960863720487389001088239849515891017099872654735985923162167857624782273518041465366389919864417486187432889741441970803273713003599449551724949460913433667 : Int) * 1099511627776 ≤ (1254852506544 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24438172942291699875097418830038278574980050330007498212573375758221313648571798629972892949396690196880807216061318578661209690863282904459733588397599736860971429265408 rfl
  have hBridge16 : (rup q11EdgeS005G022082TAtanPositive.hi) = N3.frac (1254852506544) 1099511627776 := root129_rup_cert (1254852506544 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G022082TAtanValue.lo = N3.frac (627426253271) (549755813888) := by simp only [q11EdgeS005G022082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G022082TAtanValue.hi = N3.frac (78428281659) (68719476736) := by simp only [q11EdgeS005G022082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1254852506542 : Int) * 549755813888 = (627426253271 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G022082TAtanPositive.lo) = q11EdgeS005G022082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1254852506544 : Int) * 68719476736 = (78428281659 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G022082TAtanPositive.hi) = q11EdgeS005G022082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G022082T : QI := ⟨((627426253271 : Rat) / 274877906944), ((78428281659 : Rat) / 34359738368)⟩
theorem q11EdgeS005G022082T_exact : smul 2 (atanI q11LiteralS005G022082T) = q11EdgeS005G022082T := by
  exact q11TFromAtan082_exact q11LiteralS005G022082T q11EdgeS005G022082TAtanValue q11EdgeS005G022082T q11EdgeS005G022082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G022082TAtanValue.lo = N3.frac (627426253271) (549755813888) := by simp only [q11EdgeS005G022082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G022082TAtanValue.hi = N3.frac (78428281659) (68719476736) := by simp only [q11EdgeS005G022082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G022082T.lo = N3.frac (627426253271) (274877906944) := by simp only [q11EdgeS005G022082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G022082T.hi = N3.frac (78428281659) (34359738368) := by simp only [q11EdgeS005G022082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (627426253271 : Int) * (274877906944 : Int) = (627426253271 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G022082TAtanValue.lo) = N3.frac (627426253271) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (627426253271 : Int) * 274877906944 = (627426253271 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G022082TAtanValue.lo) = q11EdgeS005G022082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (78428281659 : Int) * (34359738368 : Int) = (78428281659 : Int) * 1 * 68719476736 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G022082TAtanValue.hi) = N3.frac (78428281659) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (78428281659 : Int) * 34359738368 = (78428281659 : Int) * 34359738368 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G022082TAtanValue.hi) = q11EdgeS005G022082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
