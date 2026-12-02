/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.Edges08_08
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

def q11EdgeS005G028082PE : List EV := [q11EdgeS005G028082P00, q11EdgeS005G028082P01, q11EdgeS005G028082P02, q11EdgeS005G028082P03, q11EdgeS005G028082P04, q11EdgeS005G028082P05, q11EdgeS005G028082P06, q11EdgeS005G028082P07, q11EdgeS005G028082P08]
def q11EdgeS005G028082FE : List EV := [q11EdgeS005G028082F00, q11EdgeS005G028082F01, q11EdgeS005G028082F02, q11EdgeS005G028082F03, q11EdgeS005G028082F04]
theorem q11EdgeS005G028082PE_exact : q11PEdges q11EdgeS005G028082X q11EdgeS005G028082Y = q11EdgeS005G028082PE := by
  change [edge (q11EdgeS005G028082X - pinnedEdge 0) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 1) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 2) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 3) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 4) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 5) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 6) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 7) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X - pinnedEdge 8) q11EdgeS005G028082Y] = q11EdgeS005G028082PE
  rw [q11EdgeS005G028082P00_exact, q11EdgeS005G028082P01_exact, q11EdgeS005G028082P02_exact, q11EdgeS005G028082P03_exact, q11EdgeS005G028082P04_exact, q11EdgeS005G028082P05_exact, q11EdgeS005G028082P06_exact, q11EdgeS005G028082P07_exact, q11EdgeS005G028082P08_exact]
  rfl
theorem q11EdgeS005G028082FE_exact : q11FEdges q11EdgeS005G028082X q11EdgeS005G028082Y = q11EdgeS005G028082FE := by
  change [edge (q11EdgeS005G028082X + frequencyEdge 0) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X + frequencyEdge 1) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X + frequencyEdge 2) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X + frequencyEdge 3) q11EdgeS005G028082Y, edge (q11EdgeS005G028082X + frequencyEdge 4) q11EdgeS005G028082Y] = q11EdgeS005G028082FE
  rw [q11EdgeS005G028082F00_exact, q11EdgeS005G028082F01_exact, q11EdgeS005G028082F02_exact, q11EdgeS005G028082F03_exact, q11EdgeS005G028082F04_exact]
  rfl
def q11EdgeS005G028082W : QI := ⟨((-5897642026634484779465108186904002006015323174598209 : Rat) / 3244138228514188945847746560000000000000000000000000), ((-3931761346015207350155301533199664875608979220729139 : Rat) / 2162758819009459297231831040000000000000000000000000)⟩
def q11EdgeS005G028082D : QI := ⟨((21466734673135262940044921068193363494080144729 : Rat) / 8858660122662745281461579939840000000000000000), ((21466734712708939801157561735315238388277274841 : Rat) / 8858660122662745281461579939840000000000000000)⟩
theorem q11EdgeS005G028082WCore_exact : q11WIcore q11EdgeS005G028082X q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 = q11EdgeS005G028082W := by
  exact q11WICore082_exact q11EdgeS005G028082X q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G028082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G028082X = (Li2Lean.P0.Q11Data.N3.frac (775455904310786825089) (16113808892737770805000)) := by unfold q11EdgeS005G028082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G028082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (104889355373) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6555584711) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G028082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (80185367283) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (160370734569) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G028082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (102167709655) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (204335419313) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G028082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (234998101693) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (117499050917) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G028082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31465167063) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (251721336507) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G028082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (127290736751) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (254581473505) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G028082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30505130349) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (122020521399) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G028082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55185607867) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (220742431481) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G028082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (46347554595) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (185390218383) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G028082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-229170639077) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-229170638405) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G028082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30251485023) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-30251484211) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G028082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (796673543417) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (398336771711) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G028082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2039477369597) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (509869342401) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G028082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3586699122621) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3586699122687) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G028082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25877499927) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-6469374981) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G028082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-60787121661) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-15196780415) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G028082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-163855178015) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-20481897247) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G028082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((104889355373 : Int) * (1099511627776) - (185390218383) * (1099511627776)) * (549755813888) = (-40250431505) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (104889355373) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (185390218383) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-40250431505) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((6555584711 : Int) * (274877906944) - (46347554595) * (68719476736)) * (274877906944) = (-20125215751) * (68719476736) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (6555584711) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (46347554595) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-20125215751) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-40250431505) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-20125215751) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-25877499927 : Int) * (68719476736) - (-15196780415) * (1099511627776)) * (1099511627776) = (217270986713) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-25877499927) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-15196780415) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (217270986713) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-6469374981 : Int) * (274877906944) - (-60787121661) * (274877906944)) * (34359738368) = (6789718335) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-6469374981) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-60787121661) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (6789718335) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (217270986713) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6789718335) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-40250431505 : Int) * (1099511627776) + (217270986713) * (549755813888)) * (1099511627776) = (136770123703) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-40250431505) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (217270986713) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (136770123703) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-20125215751 : Int) * (34359738368) + (6789718335) * (274877906944)) * (274877906944) = (34192530929) * (274877906944) * (34359738368) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-20125215751) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (6789718335) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (34192530929) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (136770123703) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (34192530929) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((775455904310786825089 : Int) * (1257187716482548928405104471)) * (8448276636755700379811840000000000000000000000000) = (974893637573388058447112821906868370963448872919) * (16113808892737770805000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (775455904310786825089) (16113808892737770805000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (974893637573388058447112821906868370963448872919) (8448276636755700379811840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((775455904310786825089 : Int) * (157148464642155793327314923)) * (1056034579594462547476480000000000000000000000000) = (121861704760134629617216735024359648300420503147) * (16113808892737770805000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (775455904310786825089) (16113808892737770805000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (121861704760134629617216735024359648300420503147) (1056034579594462547476480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (16113808892737770805000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (16113808892737770805000) ≤ (775455904310786825089) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (775455904310786825089) (16113808892737770805000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (974893637573388058447112821906868370963448872919) (8448276636755700379811840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (121861704760134629617216735024359648300420503147) (1056034579594462547476480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-229170639077 : Int) * (274877906944) - (-6469374981) * (1099511627776)) * (1099511627776) = (-203293139153) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-229170639077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-6469374981) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-203293139153) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-229170638405 : Int) * (1099511627776) - (-25877499927) * (1099511627776)) * (549755813888) = (-101646569239) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-229170638405) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-25877499927) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-101646569239) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-203293139153) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-101646569239) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((974893637573388058447112821906868370963448872919 : Int) * (1099511627776) + (-203293139153) * (8448276636755700379811840000000000000000000000000)) * (8448276636755700379811840000000000000000000000000) = (-587142301412526406217291965235408392952566752081) * (8448276636755700379811840000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (974893637573388058447112821906868370963448872919) (8448276636755700379811840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-203293139153) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-587142301412526406217291965235408392952566752081) (8448276636755700379811840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((121861704760134629617216735024359648300420503147 : Int) * (549755813888) + (-101646569239) * (1056034579594462547476480000000000000000000000000)) * (1056034579594462547476480000000000000000000000000) = (-73392786964795626320472243575546319411981840603) * (1056034579594462547476480000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (121861704760134629617216735024359648300420503147) (1056034579594462547476480000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-101646569239) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-73392786964795626320472243575546319411981840603) (1056034579594462547476480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-587142301412526406217291965235408392952566752081) (8448276636755700379811840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-73392786964795626320472243575546319411981840603) (1056034579594462547476480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-587142301412526406217291965235408392952566752081 : Int) * (2000000000000000000000) + (1693147180559945309417) * (8448276636755700379811840000000000000000000000000)) * (8448276636755700379811840000000000000000000000000) = (6564945582644159254988672330176334191567481887919) * (8448276636755700379811840000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-587142301412526406217291965235408392952566752081) (8448276636755700379811840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6564945582644159254988672330176334191567481887919) (8448276636755700379811840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-73392786964795626320472243575546319411981840603 : Int) * (1000000000000000000000) + (846573590279972654709) * (1056034579594462547476480000000000000000000000000)) * (1056034579594462547476480000000000000000000000000) = (820618198542290081330801310640718734926762479397) * (1056034579594462547476480000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-73392786964795626320472243575546319411981840603) (1056034579594462547476480000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (820618198542290081330801310640718734926762479397) (1056034579594462547476480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6564945582644159254988672330176334191567481887919) (8448276636755700379811840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (820618198542290081330801310640718734926762479397) (1056034579594462547476480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((104889355373 : Int) * (1099511627776) - (160370734569) * (1099511627776)) * (274877906944) = (-13870344799) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (104889355373) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (160370734569) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-13870344799) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((6555584711 : Int) * (549755813888) - (80185367283) * (68719476736)) * (549755813888) = (-27740689595) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (6555584711) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (80185367283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-27740689595) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13870344799) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-27740689595) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-13870344799)) * (25769803776000000000000) = (-97092413593) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-13870344799) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-27740689595)) * (10307921510400000000000) = (-38836965433) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-27740689595) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((80185367283 : Int) * (1099511627776) - (204335419313) * (549755813888)) * (1099511627776) = (-43964684747) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (80185367283) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (204335419313) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-43964684747) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((160370734569 : Int) * (549755813888) - (102167709655) * (1099511627776)) * (1099511627776) = (-43964684741) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (160370734569) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (102167709655) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-43964684741) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-43964684747) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-43964684741) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-43964684747)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-43964684747) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-43964684741)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-43964684741) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((102167709655 : Int) * (549755813888) - (117499050917) * (549755813888)) * (274877906944) = (-7665670631) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (102167709655) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (117499050917) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-7665670631) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((204335419313 : Int) * (1099511627776) - (234998101693) * (1099511627776)) * (274877906944) = (-7665670595) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (204335419313) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (234998101693) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-7665670595) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7665670631) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-7665670595) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-7665670631)) * (4123168604160000000000) = (-33024523578849555643) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-7665670631) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-33024523578849555643) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-7665670595)) * (824633720832000000000) = (-6604904684751546107) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-7665670595) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-6604904684751546107) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33024523578849555643) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6604904684751546107) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0324 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((234998101693 : Int) * (1099511627776) - (251721336507) * (1099511627776)) * (549755813888) = (-8361617407) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (234998101693) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (251721336507) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8361617407) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((117499050917 : Int) * (137438953472) - (31465167063) * (549755813888)) * (549755813888) = (-8361617335) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (117499050917) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (31465167063) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-8361617335) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8361617407) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-8361617335) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-8361617407)) * (206158430208000000000000) = (-1730345869467201146303) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-8361617407) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1730345869467201146303) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-8361617335)) * (41231686041600000000000) = (-346069170913516692043) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-8361617335) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-346069170913516692043) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1730345869467201146303) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-346069170913516692043) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((31465167063 : Int) * (1099511627776) - (254581473505) * (137438953472)) * (1099511627776) = (-2860137001) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (31465167063) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (254581473505) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2860137001) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((251721336507 : Int) * (549755813888) - (127290736751) * (1099511627776)) * (1099511627776) = (-2860136995) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (251721336507) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (127290736751) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2860136995) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2860137001) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2860136995) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-2860137001)) * (8246337208320000000000) = (-14921574519522752837) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2860137001) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-14921574519522752837) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-2860136995)) * (1649267441664000000000) = (-2984314897644049963) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2860136995) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2984314897644049963) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14921574519522752837) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2984314897644049963) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((127290736751 : Int) * (549755813888) - (122020521399) * (549755813888)) * (68719476736) = (658776919) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (127290736751) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (122020521399) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (658776919) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((254581473505 : Int) * (137438953472) - (30505130349) * (1099511627776)) * (1099511627776) = (10540430713) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (254581473505) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30505130349) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (10540430713) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (658776919) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (10540430713) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (658776919)) * (6442450944000000000000) = (52975349316896762989) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (658776919) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (52975349316896762989) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10540430713)) * (103079215104000000000000) = (847605589794080521603) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10540430713) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (847605589794080521603) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (52975349316896762989) (6442450944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (847605589794080521603) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((30505130349 : Int) * (1099511627776) - (220742431481) * (137438953472)) * (1099511627776) = (23298611311) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (30505130349) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (220742431481) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23298611311) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((122020521399 : Int) * (274877906944) - (55185607867) * (549755813888)) * (549755813888) = (11649305665) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (122020521399) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (55185607867) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11649305665) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23298611311) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (11649305665) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (23298611311)) * (103079215104000000000000) = (2184244810382951388689) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (23298611311) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2184244810382951388689) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (11649305665)) * (10307921510400000000000) = (218424481216420138867) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11649305665) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (218424481216420138867) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2184244810382951388689) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (218424481216420138867) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((55185607867 : Int) * (1099511627776) - (185390218383) * (274877906944)) * (1099511627776) = (35352213085) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (55185607867) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (185390218383) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (35352213085) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((220742431481 : Int) * (274877906944) - (46347554595) * (1099511627776)) * (1099511627776) = (35352213101) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (220742431481) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (46347554595) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (35352213101) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (35352213085) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (35352213101) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (35352213085)) * (20615843020800000000000) = (662853995336679557383) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (35352213085) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (662853995336679557383) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (35352213101)) * (103079215104000000000000) = (3314269978183397786899) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (35352213101) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3314269978183397786899) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (662853995336679557383) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (3314269978183397786899) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-30251485023 : Int) * (1099511627776) - (-229170638405) * (1099511627776)) * (549755813888) = (99459576691) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-30251485023) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-229170638405) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (99459576691) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-30251484211 : Int) * (1099511627776) - (-229170639077) * (1099511627776)) * (549755813888) = (99459577433) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-30251484211) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-229170639077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (99459577433) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (99459576691) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (99459577433) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (99459576691)) * (103079215104000000000000) = (14512061378420380902581) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (99459576691) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (99459577433)) * (103079215104000000000000) = (14512061486684963369503) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (99459577433) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0620 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((796673543417 : Int) * (1099511627776) - (-30251484211) * (1099511627776)) * (274877906944) = (206731256907) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (796673543417) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-30251484211) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (206731256907) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((398336771711 : Int) * (1099511627776) - (-30251485023) * (549755813888)) * (1099511627776) = (826925028445) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (398336771711) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-30251485023) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (826925028445) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (206731256907) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (826925028445) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (206731256907)) * (27487790694400000000000) = (4493501475081782543989) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (206731256907) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (4493501475081782543989) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (826925028445)) * (65970697666560000000000) = (10784403550851243668309) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (826925028445) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10784403550851243668309) (65970697666560000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4493501475081782543989) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (10784403550851243668309) (65970697666560000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2039477369597 : Int) * (549755813888) - (398336771711) * (1099511627776)) * (1099511627776) = (1242803826175) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2039477369597) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (398336771711) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1242803826175) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((509869342401 : Int) * (1099511627776) - (796673543417) * (274877906944)) * (1099511627776) = (1242803826187) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (509869342401) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (796673543417) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1242803826187) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1242803826175) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1242803826187) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1242803826175)) * (21990232555520000000000) = (110817267185463510683) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1242803826175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (110817267185463510683) (21990232555520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1242803826187)) * (549755813888000000000000) = (2770431679663337910143) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1242803826187) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2770431679663337910143) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (110817267185463510683) (21990232555520000000000)), (Li2Lean.P0.Q11Data.N3.frac (2770431679663337910143) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3586699122621 : Int) * (274877906944) - (509869342401) * (1099511627776)) * (1099511627776) = (1547221753017) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3586699122621) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (509869342401) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1547221753017) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3586699122687 : Int) * (1099511627776) - (2039477369597) * (1099511627776)) * (549755813888) = (773610876545) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3586699122687) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2039477369597) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (773610876545) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1547221753017) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (773610876545) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1547221753017)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1547221753017) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (773610876545)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (773610876545) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (1056034579594462547476480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (528017289797231273738240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((136770123703 : Int) * (1056034579594462547476480000000000000000000000000) - (820618198542290081330801310640718734926762479397) * (1099511627776)) * (528017289797231273738240000000000000000000000000) = (-344628129449148161941889201128108400437624403761) * (1099511627776) * (1056034579594462547476480000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (136770123703) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (820618198542290081330801310640718734926762479397) (1056034579594462547476480000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-344628129449148161941889201128108400437624403761) (528017289797231273738240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((34192530929 : Int) * (8448276636755700379811840000000000000000000000000) - (6564945582644159254988672330176334191567481887919) * (274877906944)) * (8448276636755700379811840000000000000000000000000) = (-5514050065392321578489351865384082604653419387919) * (274877906944) * (8448276636755700379811840000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (34192530929) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (6564945582644159254988672330176334191567481887919) (8448276636755700379811840000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5514050065392321578489351865384082604653419387919) (8448276636755700379811840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-344628129449148161941889201128108400437624403761) (528017289797231273738240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5514050065392321578489351865384082604653419387919) (8448276636755700379811840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (-97092413593) * (1)) * (25769803776000000000000) = (-97092413593) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (10307921510400000000000) + (-38836965433) * (1)) * (10307921510400000000000) = (-38836965433) * (1) * (10307921510400000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-97092413593 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (-97092413593) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-38836965433 : Int) * (1) + (0) * (10307921510400000000000)) * (10307921510400000000000) = (-38836965433) * (10307921510400000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-97092413593 : Int) * (4123168604160000000000) + (-33024523578849555643) * (25769803776000000000000)) * (103079215104000000000000) = (-825613089859608545447) * (25769803776000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-97092413593) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-33024523578849555643) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-825613089859608545447) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-38836965433 : Int) * (824633720832000000000) + (-6604904684751546107) * (10307921510400000000000)) * (20615843020800000000000) = (-165122617196462583541) * (10307921510400000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-38836965433) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-6604904684751546107) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-165122617196462583541) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-825613089859608545447) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-165122617196462583541) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-825613089859608545447 : Int) * (206158430208000000000000) + (-1730345869467201146303) * (103079215104000000000000)) * (68719476736000000000000) = (-1127190683062139412399) * (103079215104000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-825613089859608545447) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1730345869467201146303) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1127190683062139412399) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-165122617196462583541 : Int) * (41231686041600000000000) + (-346069170913516692043) * (20615843020800000000000)) * (109951162777600000000) = (-1803505080817178291) * (20615843020800000000000) * (41231686041600000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-165122617196462583541) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-346069170913516692043) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1803505080817178291) (109951162777600000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1127190683062139412399) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1803505080817178291) (109951162777600000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-1127190683062139412399 : Int) * (8246337208320000000000) + (-14921574519522752837) * (68719476736000000000000)) * (103079215104000000000000) = (-1877305706087243529061) * (68719476736000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-1127190683062139412399) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-14921574519522752837) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1877305706087243529061) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-1803505080817178291 : Int) * (1649267441664000000000) + (-2984314897644049963) * (109951162777600000000)) * (206158430208000000000) = (-3754611388737715541) * (109951162777600000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-1803505080817178291) (109951162777600000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2984314897644049963) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3754611388737715541) (206158430208000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1877305706087243529061) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3754611388737715541) (206158430208000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-1877305706087243529061 : Int) * (6442450944000000000000) + (52975349316896762989) * (103079215104000000000000)) * (34359738368000000000000) = (-343233372338965107079) * (103079215104000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-1877305706087243529061) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (52975349316896762989) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-343233372338965107079) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-3754611388737715541 : Int) * (103079215104000000000000) + (847605589794080521603) * (206158430208000000000)) * (34359738368000000000000) = (-343233368191592416299) * (206158430208000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-3754611388737715541) (206158430208000000000)) + (Li2Lean.P0.Q11Data.N3.frac (847605589794080521603) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-343233368191592416299) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-343233372338965107079) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-343233368191592416299) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-343233372338965107079 : Int) * (103079215104000000000000) + (2184244810382951388689) * (34359738368000000000000)) * (25769803776000000000000) = (288636173341514016863) * (34359738368000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-343233372338965107079) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2184244810382951388689) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (288636173341514016863) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-343233368191592416299 : Int) * (10307921510400000000000) + (218424481216420138867) * (34359738368000000000000)) * (103079215104000000000000) = (1154544707589424139773) * (34359738368000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-343233368191592416299) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (218424481216420138867) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1154544707589424139773) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (288636173341514016863) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1154544707589424139773) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((288636173341514016863 : Int) * (20615843020800000000000) + (662853995336679557383) * (25769803776000000000000)) * (103079215104000000000000) = (4468814670049453854367) * (25769803776000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (288636173341514016863) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (662853995336679557383) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((1154544707589424139773 : Int) * (103079215104000000000000) + (3314269978183397786899) * (103079215104000000000000)) * (6442450944000000000000) = (279300917860801370417) * (103079215104000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (1154544707589424139773) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3314269978183397786899) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (4468814670049453854367)) * (51539607552000000000000) = (4468814670049453854367) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (279300917860801370417)) * (3221225472000000000000) = (279300917860801370417) * (1) * (6442450944000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (3221225472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (528017289797231273738240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (12672414955133550569717760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-344628129449148161941889201128108400437624403761 : Int) * (3221225472000000000000) - (279300917860801370417) * (528017289797231273738240000000000000000000000000)) * (12672414955133550569717760000000000000000000000000) = (-9369854797691470633646025068520317742262018893389) * (528017289797231273738240000000000000000000000000) * (3221225472000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-344628129449148161941889201128108400437624403761) (528017289797231273738240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (279300917860801370417) (3221225472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9369854797691470633646025068520317742262018893389) (12672414955133550569717760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (8448276636755700379811840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (202758639282136809115484160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-5514050065392321578489351865384082604653419387919 : Int) * (51539607552000000000000) - (4468814670049453854367) * (8448276636755700379811840000000000000000000000000)) * (202758639282136809115484160000000000000000000000000) = (-149917676562150067638324726163580945000801938356931) * (8448276636755700379811840000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-5514050065392321578489351865384082604653419387919) (8448276636755700379811840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4468814670049453854367) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-149917676562150067638324726163580945000801938356931) (202758639282136809115484160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9369854797691470633646025068520317742262018893389) (12672414955133550569717760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-149917676562150067638324726163580945000801938356931) (202758639282136809115484160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (14512061378420380902581) * (1)) * (103079215104000000000000) = (14512061378420380902581) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (103079215104000000000000) + (14512061486684963369503) * (1)) * (103079215104000000000000) = (14512061486684963369503) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((14512061378420380902581 : Int) * (27487790694400000000000) + (4493501475081782543989) * (103079215104000000000000)) * (412316860416000000000000) = (125450767639908261770159) * (103079215104000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (14512061378420380902581) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4493501475081782543989) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (125450767639908261770159) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((14512061486684963369503 : Int) * (65970697666560000000000) + (10784403550851243668309) * (103079215104000000000000)) * (549755813888000000000000) = (167267690852746835206591) * (103079215104000000000000) * (65970697666560000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (14512061486684963369503) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10784403550851243668309) (65970697666560000000000)) = (Li2Lean.P0.Q11Data.N3.frac (167267690852746835206591) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (125450767639908261770159) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (167267690852746835206591) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((125450767639908261770159 : Int) * (21990232555520000000000) + (110817267185463510683) * (412316860416000000000000)) * (1649267441664000000000000) = (510114365598542810381861) * (412316860416000000000000) * (21990232555520000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (125450767639908261770159) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (110817267185463510683) (21990232555520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((167267690852746835206591 : Int) * (549755813888000000000000) + (2770431679663337910143) * (549755813888000000000000)) * (274877906944000000000000) = (85019061266205086558367) * (549755813888000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (167267690852746835206591) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2770431679663337910143) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((510114365598542810381861 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (510114365598542810381861) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((85019061266205086558367 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (85019061266205086558367) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (12672414955133550569717760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (3244138228514188945847746560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-9369854797691470633646025068520317742262018893389 : Int) * (274877906944000000000000) - (85019061266205086558367) * (12672414955133550569717760000000000000000000000000)) * (3244138228514188945847746560000000000000000000000000) = (-3402086811717507364159590636001620117220811455848209) * (12672414955133550569717760000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-9369854797691470633646025068520317742262018893389) (12672414955133550569717760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (85019061266205086558367) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3402086811717507364159590636001620117220811455848209) (3244138228514188945847746560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (202758639282136809115484160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (6488276457028377891695493120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-149917676562150067638324726163580945000801938356931 : Int) * (1649267441664000000000000) - (510114365598542810381861) * (202758639282136809115484160000000000000000000000000)) * (6488276457028377891695493120000000000000000000000000) = (-6804173609142875779251489609634590227176078287187417) * (202758639282136809115484160000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-149917676562150067638324726163580945000801938356931) (202758639282136809115484160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (510114365598542810381861) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6804173609142875779251489609634590227176078287187417) (6488276457028377891695493120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3402086811717507364159590636001620117220811455848209) (3244138228514188945847746560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6804173609142875779251489609634590227176078287187417) (6488276457028377891695493120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (68719476736) - (-20481897247) * (51539607552000000000000)) * (51539607552000000000000) = (19823436505675458314171) * (51539607552000000000000) * (68719476736) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-20481897247) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (549755813888) - (-163855178015) * (103079215104000000000000)) * (103079215104000000000000) = (39646873018747969454039) * (103079215104000000000000) * (549755813888) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-163855178015) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G028082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (19823436505675458314171)) * (25769803776000000000000) = (19823436505675458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (39646873018747969454039)) * (51539607552000000000000) = (39646873018747969454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G028082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (3244138228514188945847746560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (3244138228514188945847746560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-3402086811717507364159590636001620117220811455848209 : Int) * (51539607552000000000000) - (39646873018747969454039) * (3244138228514188945847746560000000000000000000000000)) * (3244138228514188945847746560000000000000000000000000) = (-5897642026634484779465108186904002006015323174598209) * (3244138228514188945847746560000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-3402086811717507364159590636001620117220811455848209) (3244138228514188945847746560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (39646873018747969454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5897642026634484779465108186904002006015323174598209) (3244138228514188945847746560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (6488276457028377891695493120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (2162758819009459297231831040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-6804173609142875779251489609634590227176078287187417 : Int) * (25769803776000000000000) - (19823436505675458314171) * (6488276457028377891695493120000000000000000000000000)) * (2162758819009459297231831040000000000000000000000000) = (-3931761346015207350155301533199664875608979220729139) * (6488276457028377891695493120000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-6804173609142875779251489609634590227176078287187417) (6488276457028377891695493120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (19823436505675458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3931761346015207350155301533199664875608979220729139) (2162758819009459297231831040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G028082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5897642026634484779465108186904002006015323174598209) (3244138228514188945847746560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3931761346015207350155301533199664875608979220729139) (2162758819009459297231831040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G028082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5897642026634484779465108186904002006015323174598209) (3244138228514188945847746560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3931761346015207350155301533199664875608979220729139) (2162758819009459297231831040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G028082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G028082FS48.v))) q11EdgeS005G028082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082E0.g q11EdgeS005G028082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G028082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F00.g q11EdgeS005G028082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P00.g q11EdgeS005G028082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P01.g q11EdgeS005G028082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P02.g q11EdgeS005G028082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P03.g q11EdgeS005G028082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P04.g q11EdgeS005G028082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P05.g q11EdgeS005G028082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P06.g q11EdgeS005G028082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082P07.g q11EdgeS005G028082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F01.g q11EdgeS005G028082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F02.g q11EdgeS005G028082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F03.g q11EdgeS005G028082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G028082F04.g q11EdgeS005G028082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G028082FS48.v))) = q11EdgeS005G028082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G028082DCore_exact : q11DIcore q11EdgeS005G028082Xp q11EdgeS005G028082Yp q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 = q11EdgeS005G028082D := by
  refine q11DICore082_exact q11EdgeS005G028082Xp q11EdgeS005G028082Yp q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 q11EdgeGlobals082L11 q11EdgeS005G028082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G028082Xp = N3.frac (-2204006358882300000) (3222761778547554161) := by simp only [q11EdgeS005G028082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G028082Yp = N3.frac (-623512447287389902869) (644552355709510832200) := by simp only [q11EdgeS005G028082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G028082FS48.c0 = N3.frac (-950152836184196187895481857506074341520955457683994886214742323168736918602604978650460912549913280919065080948941584378807898922370854656766091260367839299935321088016908931724510195445792146244381563773533898116855403413142308687998314020457615333744360159276471848361708032850247994597153777090412852956208647531807726650292562330622421142416924175798274268574172048479925910702669962091453389726536971820893712214315934147015545443039636352134937854611162246665022825353643284869643848245375024241742804465947897674220729739945751413184492662844129123650741514316576232547735182571663251410015065382355457446081146558464972711389868030029798233870902388665412667632771547969913132868789374420619051869582262671307216441851327660893966613272883109995404678547509207038112222389580381155309481611766082203776370371236969543374857557573751080571953502040918522262728786307045675601867519) (2482869011986886995231865842760356707072212369290727708129256505377139641740483210687062504974755942914034111834165724829662736062450666618359963065958171468858216236619452661782676557440769697248376061356797664632251065326719113100419330460594037078835963151543703348677165371172990638363476552176777954933208280214458504350663068675190022368856431073730337616019326642824459742826364677536380961184617936829843500635088242209891433520491275623073175128316247473531637122750498135864879550521281269819495663767570845548775832782511079724285989331785286736919984494461990395253462247713783877068366429497991757605276985027916715442709666132034702190176475262217465280063675550530471281354474889765778661715414753969989740212823569005479430875671856737083442660837994705833481899336936934195718158727141269641591201169371809070630736369835491869947449598750150753199938605692954324398132481) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G028082FS48.c1 = N3.frac (6542064601211794645341516721109619656888960295768333009277618196294960717667968858496694508449380095067332446074209813403596358401310069165074261891523118284773340836987093987025328700036745347951497655866263003438369145553311769383482769183566179078189576258432496641892638609604833406667111398416000994488568375240477020141807403155725745984620635089705090187150144870825417104033742505634217985131797614314060375844377786146237443208445936200966124501378767121099042240405802980586439762451676001858724247002880014808533746112139636706180392792024248711119627887816673996494696041386498943570942923176238582303942512579914049904547222290632823694171912145461147677997275875232020027721735914716049431805694253381744797237563939261764459991040679150674672323413655666410860019221405514149677232908934315273028769625532492124228072843517596016676818197390280544469245259725889590896213797445747521399196559) (8001695352971468504169904337347830911195473350450626237845314324391465037725414371766037024291919051167709891909384615729439411007031076745910620378568484729178090828360974189072313230358364305936547101881928896945187026339203045458418368837117813110919626310916385508757803761519312999940513178404510508922078565185019181699444373101633667339444577847660047593973470567377929382377211498215109645841156912526255164074897070402793075103669152642903240432249432503078097021004184894429687807109363383613312862767895366559126541924116630293243814491028908811136710784483405153624115051361018466160677120827956084113666006471521062205637559463571174393630008130463916982772018171414606362522811051394559285245699004139043440187096535029245153159129224138450313030989228821273254845913017882222584612519816681201616548056836611404820039337421697940093845894304819298284098774665776849061829643054252478600803441) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G028082FS48.s0 = N3.frac (-2293871861847533200382929363720354370806761761934943057501494468805534303707889818137670421454311240999901908746751683106811877395532842908898176066036510902920143231012842659327439550709685757479858533243096252382895979841561162289508732714582633621331372969018589904822675155520127951186819628269748065977697664644301779815799450996735126459818129131959147093485065980485766525129082946163550564634273012830774500338134904105016824495564419712382637102741401528956504951745988706500693189429548264381655709578786705417788987035567919170320100729534791092509798966382369726473026551151838886809402746288112036123226702008750154540266869898494972334372093789224240541197089743890041293740140260691751112476369317639465674993222285081817244307561522202477662776013610527608354253767927520088118853915803959965186838946881591745383806625639680177186380368451989679605717644050300848000000000) (2482869011986886995231865842760356707072212369290727708129256505377139641740483210687062504974755942914034111834165724829662736062450666618359963065958171468858216236619452661782676557440769697248376061356797664632251065326719113100419330460594037078835963151543703348677165371172990638363476552176777954933208280214458504350663068675190022368856431073730337616019326642824459742826364677536380961184617936829843500635088242209891433520491275623073175128316247473531637122750498135864879550521281269819495663767570845548775832782511079724285989331785286736919984494461990395253462247713783877068366429497991757605276985027916715442709666132034702190176475262217465280063675550530471281354474889765778661715414753969989740212823569005479430875671856737083442660837994705833481899336936934195718158727141269641591201169371809070630736369835491869947449598750150753199938605692954324398132481) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G028082FS48.s1 = N3.frac (4607441727828660908979682391973053373724713294996863610685213988191623001249280969354340231761429142301667199032477476532161176521023078816747453420221598567223531030480079298002407969365811955583285400941970419866200067381177519316896963767247533094919545469763830880447234585942503668052227129373108628626694423655069869282285194356366865532514298531329166247407587278022382748282830729193191941360658333105401357941013408543013152013819133669634451774527160358848445769581333763835224943645539628973863532500432941690212260689318032950715422885766348531622919890798328542421980205672028435609700136387096286828449718093823720222564684701294835413215138397568413385253171918333500961916023238710829626796719888943794852773748128005028545807169166706275745555605660512566197839726296942566451257905046803305281215398838867503531957661489146797162353735566830625295089247055242421762210343012233289000000000) (8001695352971468504169904337347830911195473350450626237845314324391465037725414371766037024291919051167709891909384615729439411007031076745910620378568484729178090828360974189072313230358364305936547101881928896945187026339203045458418368837117813110919626310916385508757803761519312999940513178404510508922078565185019181699444373101633667339444577847660047593973470567377929382377211498215109645841156912526255164074897070402793075103669152642903240432249432503078097021004184894429687807109363383613312862767895366559126541924116630293243814491028908811136710784483405153624115051361018466160677120827956084113666006471521062205637559463571174393630008130463916982772018171414606362522811051394559285245699004139043440187096535029245153159129224138450313030989228821273254845913017882222584612519816681201616548056836611404820039337421697940093845894304819298284098774665776849061829643054252478600803441) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G028082FS48.v.lo = N3.frac (-163855178015) (549755813888) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G028082FS48.v.hi = N3.frac (-20481897247) (68719476736) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G028082FS48.d.lo = N3.frac (87521913725) (1099511627776) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G028082FS48.d.hi = N3.frac (87521914591) (1099511627776) := by simp only [q11LiteralS005G028082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G028082P00.g.lo = N3.frac (104889355373) (1099511627776) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G028082P00.g.hi = N3.frac (6555584711) (68719476736) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G028082P00.l.lo = N3.frac (-482175878451) (1099511627776) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G028082P00.l.hi = N3.frac (-964351756899) (2199023255552) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G028082P00.a.lo = N3.frac (-87506362379) (274877906944) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G028082P00.a.hi = N3.frac (-175012724757) (549755813888) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G028082PE.getD 0 dflt).g.lo = q11EdgeS005G028082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G028082PE.getD 0 dflt).g.lo = N3.frac (104889355373) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G028082PE.getD 0 dflt).g.hi = q11EdgeS005G028082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G028082PE.getD 0 dflt).g.hi = N3.frac (6555584711) (68719476736) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G028082PE.getD 0 dflt).l.lo = q11EdgeS005G028082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G028082PE.getD 0 dflt).l.lo = N3.frac (-482175878451) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G028082PE.getD 0 dflt).l.hi = q11EdgeS005G028082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G028082PE.getD 0 dflt).l.hi = N3.frac (-964351756899) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G028082PE.getD 0 dflt).a.lo = q11EdgeS005G028082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G028082PE.getD 0 dflt).a.lo = N3.frac (-87506362379) (274877906944) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G028082PE.getD 0 dflt).a.hi = q11EdgeS005G028082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G028082PE.getD 0 dflt).a.hi = N3.frac (-175012724757) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2204006358882300000 : Int) * 1 < (0 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge38 : q11EdgeS005G028082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2204006358882300000 : Int) * (-964351756899 : Int) * (221466503066568632036539498496 : Int) = (66419918887647309967312115625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) = N3.frac (66419918887647309967312115625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2204006358882300000 : Int) * (-482175878451 : Int) * (110733251533284316018269749248 : Int) = (33209959443926967781728665625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) = N3.frac (33209959443926967781728665625) (110733251533284316018269749248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (644552355709510832200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-623512447287389902869 : Int) * 1 < (0 : Int) * 644552355709510832200 := by decide +kernel
  have hBridge52 : q11EdgeS005G028082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-623512447287389902869 : Int) * (-175012724757 : Int) * (354346404906509811258463197593600 : Int) = (109122612319671440347753261627833 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi) = N3.frac (109122612319671440347753261627833) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-623512447287389902869 : Int) * (-87506362379 : Int) * (177173202453254905629231598796800 : Int) = (54561306160147476397520325765351 : Int) * 644552355709510832200 * 274877906944 := by decide +kernel
  have hBridge62 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo) = N3.frac (54561306160147476397520325765351) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((66419918887647309967312115625 : Int) * 354346404906509811258463197593600 + (109122612319671440347753261627833 : Int) * 221466503066568632036539498496) * (354346404906509811258463197593600 : Int) = (215394482539907136295452646627833 : Int) * 221466503066568632036539498496 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) = N3.frac (215394482539907136295452646627833) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((33209959443926967781728665625 : Int) * 177173202453254905629231598796800 + (54561306160147476397520325765351 : Int) * 110733251533284316018269749248) * (177173202453254905629231598796800 : Int) = (107697241270430624848286190765351 : Int) * 110733251533284316018269749248 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) = N3.frac (107697241270430624848286190765351) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G028082P01.g.lo = N3.frac (80185367283) (549755813888) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G028082P01.g.hi = N3.frac (160370734569) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G028082P01.l.lo = N3.frac (-802223928745) (2199023255552) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G028082P01.l.hi = N3.frac (-802223928743) (2199023255552) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G028082P01.a.lo = N3.frac (-538952847219) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G028082P01.a.hi = N3.frac (-538952847217) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G028082PE.getD 1 dflt).g.lo = q11EdgeS005G028082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G028082PE.getD 1 dflt).g.lo = N3.frac (80185367283) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G028082PE.getD 1 dflt).g.hi = q11EdgeS005G028082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G028082PE.getD 1 dflt).g.hi = N3.frac (160370734569) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G028082PE.getD 1 dflt).l.lo = q11EdgeS005G028082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G028082PE.getD 1 dflt).l.lo = N3.frac (-802223928745) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G028082PE.getD 1 dflt).l.hi = q11EdgeS005G028082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G028082PE.getD 1 dflt).l.hi = N3.frac (-802223928743) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G028082PE.getD 1 dflt).a.lo = q11EdgeS005G028082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G028082PE.getD 1 dflt).a.lo = N3.frac (-538952847219) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G028082PE.getD 1 dflt).a.hi = q11EdgeS005G028082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G028082PE.getD 1 dflt).a.hi = N3.frac (-538952847217) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2204006358882300000 : Int) * (-802223928743 : Int) * (221466503066568632036539498496 : Int) = (55253332506159785010123403125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) = N3.frac (55253332506159785010123403125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2204006358882300000 : Int) * (-802223928745 : Int) * (221466503066568632036539498496 : Int) = (55253332506297535407553546875 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) = N3.frac (55253332506297535407553546875) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-623512447287389902869 : Int) * (-538952847217 : Int) * (708692809813019622516926395187200 : Int) = (336043808740778416411664626965573 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi) = N3.frac (336043808740778416411664626965573) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-623512447287389902869 : Int) * (-538952847219 : Int) * (708692809813019622516926395187200 : Int) = (336043808742025441306239406771311 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo) = N3.frac (336043808742025441306239406771311) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((55253332506159785010123403125 : Int) * 708692809813019622516926395187200 + (336043808740778416411664626965573 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (512854472760489728444059516965573 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) = N3.frac (512854472760489728444059516965573) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((55253332506297535407553546875 : Int) * 708692809813019622516926395187200 + (336043808742025441306239406771311 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (512854472762177554610410756771311 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) = N3.frac (512854472762177554610410756771311) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G028082P02.g.lo = N3.frac (102167709655) (549755813888) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G028082P02.g.hi = N3.frac (204335419313) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G028082P02.l.lo = N3.frac (-600001678443) (2199023255552) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G028082P02.l.hi = N3.frac (-600001678441) (2199023255552) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G028082P02.a.lo = N3.frac (-698809154671) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G028082P02.a.hi = N3.frac (-698809154669) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G028082PE.getD 2 dflt).g.lo = q11EdgeS005G028082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G028082PE.getD 2 dflt).g.lo = N3.frac (102167709655) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G028082PE.getD 2 dflt).g.hi = q11EdgeS005G028082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G028082PE.getD 2 dflt).g.hi = N3.frac (204335419313) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G028082PE.getD 2 dflt).l.lo = q11EdgeS005G028082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G028082PE.getD 2 dflt).l.lo = N3.frac (-600001678443) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G028082PE.getD 2 dflt).l.hi = q11EdgeS005G028082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G028082PE.getD 2 dflt).l.hi = N3.frac (-600001678441) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G028082PE.getD 2 dflt).a.lo = q11EdgeS005G028082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G028082PE.getD 2 dflt).a.lo = N3.frac (-698809154671) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G028082PE.getD 2 dflt).a.hi = q11EdgeS005G028082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G028082PE.getD 2 dflt).a.hi = N3.frac (-698809154669) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2204006358882300000 : Int) * (-600001678441 : Int) * (221466503066568632036539498496 : Int) = (41325234832000531523952946875 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) = N3.frac (41325234832000531523952946875) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2204006358882300000 : Int) * (-600001678443 : Int) * (221466503066568632036539498496 : Int) = (41325234832138281921383090625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) = N3.frac (41325234832138281921383090625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-623512447287389902869 : Int) * (-698809154669 : Int) * (708692809813019622516926395187200 : Int) = (435716206214500360127291907845361 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi) = N3.frac (435716206214500360127291907845361) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-623512447287389902869 : Int) * (-698809154671 : Int) * (708692809813019622516926395187200 : Int) = (435716206215747385021866687651099 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo) = N3.frac (435716206215747385021866687651099) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((41325234832000531523952946875 : Int) * 708692809813019622516926395187200 + (435716206214500360127291907845361 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (567956957676902061003941337845361 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) = N3.frac (567956957676902061003941337845361) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((41325234832138281921383090625 : Int) * 708692809813019622516926395187200 + (435716206215747385021866687651099 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (567956957678589887170292577651099 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) = N3.frac (567956957678589887170292577651099) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G028082P03.g.lo = N3.frac (234998101693) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G028082P03.g.hi = N3.frac (117499050917) (549755813888) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G028082P03.l.lo = N3.frac (-379625410907) (2199023255552) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G028082P03.l.hi = N3.frac (-379625410423) (2199023255552) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G028082P03.a.lo = N3.frac (-830567405725) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G028082P03.a.hi = N3.frac (-830567405723) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G028082PE.getD 3 dflt).g.lo = q11EdgeS005G028082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G028082PE.getD 3 dflt).g.lo = N3.frac (234998101693) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G028082PE.getD 3 dflt).g.hi = q11EdgeS005G028082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G028082PE.getD 3 dflt).g.hi = N3.frac (117499050917) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G028082PE.getD 3 dflt).l.lo = q11EdgeS005G028082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G028082PE.getD 3 dflt).l.lo = N3.frac (-379625410907) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G028082PE.getD 3 dflt).l.hi = q11EdgeS005G028082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G028082PE.getD 3 dflt).l.hi = N3.frac (-379625410423) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G028082PE.getD 3 dflt).a.lo = q11EdgeS005G028082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G028082PE.getD 3 dflt).a.lo = N3.frac (-830567405725) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G028082PE.getD 3 dflt).a.hi = q11EdgeS005G028082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G028082PE.getD 3 dflt).a.hi = N3.frac (-830567405723) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2204006358882300000 : Int) * (-379625410423 : Int) * (221466503066568632036539498496 : Int) = (26146775580174842782819153125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) = N3.frac (26146775580174842782819153125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2204006358882300000 : Int) * (-379625410907 : Int) * (221466503066568632036539498496 : Int) = (26146775613510438960913940625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) = N3.frac (26146775613510438960913940625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-623512447287389902869 : Int) * (-830567405723 : Int) * (708692809813019622516926395187200 : Int) = (517869115779486220237890284719287 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi) = N3.frac (517869115779486220237890284719287) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-623512447287389902869 : Int) * (-830567405725 : Int) * (28347712392520784900677055807488 : Int) = (20714764631229329805298602581001 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo) = N3.frac (20714764631229329805298602581001) (28347712392520784900677055807488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((26146775580174842782819153125 : Int) * 708692809813019622516926395187200 + (517869115779486220237890284719287 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (601538797636045717142911574719287 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) = N3.frac (601538797636045717142911574719287) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((26146775613510438960913940625 : Int) * 28347712392520784900677055807488 + (20714764631229329805298602581001 : Int) * 221466503066568632036539498496) * (28347712392520784900677055807488 : Int) = (24061551909758665992295586981001 : Int) * 221466503066568632036539498496 * 28347712392520784900677055807488 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) = N3.frac (24061551909758665992295586981001) (28347712392520784900677055807488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G028082P04.g.lo = N3.frac (31465167063) (137438953472) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G028082P04.g.hi = N3.frac (251721336507) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G028082P04.l.lo = N3.frac (-155808946459) (2199023255552) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G028082P04.l.hi = N3.frac (-155808946457) (2199023255552) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G028082P04.a.lo = N3.frac (-938140948191) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G028082P04.a.hi = N3.frac (-938140948189) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G028082PE.getD 4 dflt).g.lo = q11EdgeS005G028082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G028082PE.getD 4 dflt).g.lo = N3.frac (31465167063) (137438953472) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G028082PE.getD 4 dflt).g.hi = q11EdgeS005G028082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G028082PE.getD 4 dflt).g.hi = N3.frac (251721336507) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G028082PE.getD 4 dflt).l.lo = q11EdgeS005G028082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G028082PE.getD 4 dflt).l.lo = N3.frac (-155808946459) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G028082PE.getD 4 dflt).l.hi = q11EdgeS005G028082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G028082PE.getD 4 dflt).l.hi = N3.frac (-155808946457) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G028082PE.getD 4 dflt).a.lo = q11EdgeS005G028082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G028082PE.getD 4 dflt).a.lo = N3.frac (-938140948191) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G028082PE.getD 4 dflt).a.hi = q11EdgeS005G028082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G028082PE.getD 4 dflt).a.hi = N3.frac (-938140948189) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2204006358882300000 : Int) * (-155808946457 : Int) * (221466503066568632036539498496 : Int) = (10731372148811868970781596875 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) = N3.frac (10731372148811868970781596875) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2204006358882300000 : Int) * (-155808946459 : Int) * (221466503066568632036539498496 : Int) = (10731372148949619368211740625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) = N3.frac (10731372148949619368211740625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-623512447287389902869 : Int) * (-938140948189 : Int) * (708692809813019622516926395187200 : Int) = (584942558505835844460468271454241 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi) = N3.frac (584942558505835844460468271454241) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-623512447287389902869 : Int) * (-938140948191 : Int) * (708692809813019622516926395187200 : Int) = (584942558507082869355043051259979 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo) = N3.frac (584942558507082869355043051259979) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((10731372148811868970781596875 : Int) * 708692809813019622516926395187200 + (584942558505835844460468271454241 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (619282949382033825166969381454241 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) = N3.frac (619282949382033825166969381454241) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((10731372148949619368211740625 : Int) * 708692809813019622516926395187200 + (584942558507082869355043051259979 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (619282949383721651333320621259979 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) = N3.frac (619282949383721651333320621259979) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G028082P05.g.lo = N3.frac (127290736751) (549755813888) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G028082P05.g.hi = N3.frac (254581473505) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G028082P05.l.lo = N3.frac (62997627595) (2199023255552) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G028082P05.l.hi = N3.frac (62997627597) (2199023255552) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G028082P05.a.lo = N3.frac (-1026055291197) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G028082P05.a.hi = N3.frac (-1026055291195) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G028082PE.getD 5 dflt).g.lo = q11EdgeS005G028082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G028082PE.getD 5 dflt).g.lo = N3.frac (127290736751) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G028082PE.getD 5 dflt).g.hi = q11EdgeS005G028082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G028082PE.getD 5 dflt).g.hi = N3.frac (254581473505) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G028082PE.getD 5 dflt).l.lo = q11EdgeS005G028082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G028082PE.getD 5 dflt).l.lo = N3.frac (62997627595) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G028082PE.getD 5 dflt).l.hi = q11EdgeS005G028082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G028082PE.getD 5 dflt).l.hi = N3.frac (62997627597) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G028082PE.getD 5 dflt).a.lo = q11EdgeS005G028082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G028082PE.getD 5 dflt).a.lo = N3.frac (-1026055291197) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G028082PE.getD 5 dflt).a.hi = q11EdgeS005G028082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G028082PE.getD 5 dflt).a.hi = N3.frac (-1026055291195) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2204006358882300000 : Int) * (62997627597 : Int) * (221466503066568632036539498496 : Int) = (-4338974119321470892338534375 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) = N3.frac (-4338974119321470892338534375) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2204006358882300000 : Int) * (62997627595 : Int) * (221466503066568632036539498496 : Int) = (-4338974119183720494908390625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) = N3.frac (-4338974119183720494908390625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-623512447287389902869 : Int) * (-1026055291195 : Int) * (141738561962603924503385279037440 : Int) = (127951649133033986927950912187691 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi) = N3.frac (127951649133033986927950912187691) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-623512447287389902869 : Int) * (-1026055291197 : Int) * (708692809813019622516926395187200 : Int) = (639758245666416959534329340744193 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo) = N3.frac (639758245666416959534329340744193) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-4338974119321470892338534375 : Int) * 141738561962603924503385279037440 + (127951649133033986927950912187691 : Int) * 221466503066568632036539498496) * (141738561962603924503385279037440 : Int) = (125174705696668245556854250187691 : Int) * 221466503066568632036539498496 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) = N3.frac (125174705696668245556854250187691) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-4338974119183720494908390625 : Int) * 708692809813019622516926395187200 + (639758245666416959534329340744193 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (625873528485029053950622490744193 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) = N3.frac (625873528485029053950622490744193) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G028082P06.g.lo = N3.frac (30505130349) (137438953472) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G028082P06.g.hi = N3.frac (122020521399) (549755813888) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G028082P06.l.lo = N3.frac (68138267267) (549755813888) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G028082P06.l.hi = N3.frac (272553069077) (2199023255552) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G028082P06.a.lo = N3.frac (-1098384065835) (1099511627776) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G028082P06.a.hi = N3.frac (-1098384065833) (1099511627776) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G028082PE.getD 6 dflt).g.lo = q11EdgeS005G028082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G028082PE.getD 6 dflt).g.lo = N3.frac (30505130349) (137438953472) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G028082PE.getD 6 dflt).g.hi = q11EdgeS005G028082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G028082PE.getD 6 dflt).g.hi = N3.frac (122020521399) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G028082PE.getD 6 dflt).l.lo = q11EdgeS005G028082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G028082PE.getD 6 dflt).l.lo = N3.frac (68138267267) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G028082PE.getD 6 dflt).l.hi = q11EdgeS005G028082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G028082PE.getD 6 dflt).l.hi = N3.frac (272553069077) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G028082PE.getD 6 dflt).a.lo = q11EdgeS005G028082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G028082PE.getD 6 dflt).a.lo = N3.frac (-1098384065835) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G028082PE.getD 6 dflt).a.hi = q11EdgeS005G028082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G028082PE.getD 6 dflt).a.hi = N3.frac (-1098384065833) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2204006358882300000 : Int) * (272553069077 : Int) * (221466503066568632036539498496 : Int) = (-18772146793081086387894909375 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) = N3.frac (-18772146793081086387894909375) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2204006358882300000 : Int) * (68138267267 : Int) * (55366625766642158009134874624 : Int) = (-4693036698115302399864815625 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) = N3.frac (-4693036698115302399864815625) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-623512447287389902869 : Int) * (-1098384065833 : Int) * (708692809813019622516926395187200 : Int) = (684856136949007413343603171574877 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi) = N3.frac (684856136949007413343603171574877) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-623512447287389902869 : Int) * (-1098384065835 : Int) * (141738561962603924503385279037440 : Int) = (136971227390050887647635590276123 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo) = N3.frac (136971227390050887647635590276123) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-18772146793081086387894909375 : Int) * 708692809813019622516926395187200 + (684856136949007413343603171574877 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (624785267211147936902339461574877 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) = N3.frac (624785267211147936902339461574877) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-4693036698115302399864815625 : Int) * 141738561962603924503385279037440 + (136971227390050887647635590276123 : Int) * 55366625766642158009134874624) * (141738561962603924503385279037440 : Int) = (124957053442875713503981662276123 : Int) * 55366625766642158009134874624 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) = N3.frac (124957053442875713503981662276123) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G028082P07.g.lo = N3.frac (55185607867) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G028082P07.g.hi = N3.frac (220742431481) (1099511627776) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G028082P07.l.lo = N3.frac (58888474325) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G028082P07.l.hi = N3.frac (471107794619) (2199023255552) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G028082P07.a.lo = N3.frac (-289612023207) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G028082P07.a.hi = N3.frac (-579224046413) (549755813888) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G028082PE.getD 7 dflt).g.lo = q11EdgeS005G028082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G028082PE.getD 7 dflt).g.lo = N3.frac (55185607867) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G028082PE.getD 7 dflt).g.hi = q11EdgeS005G028082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G028082PE.getD 7 dflt).g.hi = N3.frac (220742431481) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G028082PE.getD 7 dflt).l.lo = q11EdgeS005G028082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G028082PE.getD 7 dflt).l.lo = N3.frac (58888474325) (274877906944) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G028082PE.getD 7 dflt).l.hi = q11EdgeS005G028082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G028082PE.getD 7 dflt).l.hi = N3.frac (471107794619) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G028082PE.getD 7 dflt).a.lo = q11EdgeS005G028082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G028082PE.getD 7 dflt).a.lo = N3.frac (-289612023207) (274877906944) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G028082PE.getD 7 dflt).a.hi = q11EdgeS005G028082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G028082PE.getD 7 dflt).a.hi = N3.frac (-579224046413) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2204006358882300000 : Int) * (471107794619 : Int) * (221466503066568632036539498496 : Int) = (-32447642970602893587323240625 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) = N3.frac (-32447642970602893587323240625) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2204006358882300000 : Int) * (58888474325 : Int) * (27683312883321079004567437312 : Int) = (-4055955371161783101467109375 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge388 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) = N3.frac (-4055955371161783101467109375) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-623512447287389902869 : Int) * (-579224046413 : Int) * (354346404906509811258463197593600 : Int) = (361153402706674345049021217858897 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi) = N3.frac (361153402706674345049021217858897) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-623512447287389902869 : Int) * (-289612023207 : Int) * (177173202453254905629231598796800 : Int) = (180576701353648928748154303880883 : Int) * 644552355709510832200 * 274877906944 := by decide +kernel
  have hBridge398 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo) = N3.frac (180576701353648928748154303880883) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-32447642970602893587323240625 : Int) * 354346404906509811258463197593600 + (361153402706674345049021217858897 : Int) * 221466503066568632036539498496) * (354346404906509811258463197593600 : Int) = (309237173953709715309304032858897 : Int) * 221466503066568632036539498496 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) = N3.frac (309237173953709715309304032858897) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-4055955371161783101467109375 : Int) * 177173202453254905629231598796800 + (180576701353648928748154303880883 : Int) * 27683312883321079004567437312) * (177173202453254905629231598796800 : Int) = (154618586978213516898764803880883 : Int) * 27683312883321079004567437312 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) = N3.frac (154618586978213516898764803880883) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G028082P08.g.lo = N3.frac (46347554595) (274877906944) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G028082P08.g.hi = N3.frac (185390218383) (1099511627776) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G028082P08.l.lo = N3.frac (658277537407) (2199023255552) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G028082P08.l.hi = N3.frac (658277537409) (2199023255552) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G028082P08.a.lo = N3.frac (-604420656295) (549755813888) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G028082P08.a.hi = N3.frac (-302210328147) (274877906944) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G028082PE.getD 8 dflt).g.lo = q11EdgeS005G028082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G028082PE.getD 8 dflt).g.lo = N3.frac (46347554595) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G028082PE.getD 8 dflt).g.hi = q11EdgeS005G028082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G028082PE.getD 8 dflt).g.hi = N3.frac (185390218383) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G028082PE.getD 8 dflt).l.lo = q11EdgeS005G028082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G028082PE.getD 8 dflt).l.lo = N3.frac (658277537407) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G028082PE.getD 8 dflt).l.hi = q11EdgeS005G028082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G028082PE.getD 8 dflt).l.hi = N3.frac (658277537409) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G028082PE.getD 8 dflt).a.lo = q11EdgeS005G028082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G028082PE.getD 8 dflt).a.lo = N3.frac (-604420656295) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G028082PE.getD 8 dflt).a.hi = q11EdgeS005G028082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G028082PE.getD 8 dflt).a.hi = N3.frac (-302210328147) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2204006358882300000 : Int) * (658277537409 : Int) * (221466503066568632036539498496 : Int) = (-45338996198713034927436271875 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) = N3.frac (-45338996198713034927436271875) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2204006358882300000 : Int) * (658277537407 : Int) * (221466503066568632036539498496 : Int) = (-45338996198575284530006128125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) = N3.frac (-45338996198575284530006128125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-623512447287389902869 : Int) * (-302210328147 : Int) * (177173202453254905629231598796800 : Int) = (188431901298461142561174946753743 : Int) * 644552355709510832200 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi) = N3.frac (188431901298461142561174946753743) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-623512447287389902869 : Int) * (-604420656295 : Int) * (70869280981301962251692639518720 : Int) = (75372760519509159513927456682071 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo) = N3.frac (75372760519509159513927456682071) (70869280981301962251692639518720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-45338996198713034927436271875 : Int) * 177173202453254905629231598796800 + (188431901298461142561174946753743 : Int) * 221466503066568632036539498496) * (177173202453254905629231598796800 : Int) = (152160704339490714619225929253743 : Int) * 221466503066568632036539498496 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi)) = N3.frac (152160704339490714619225929253743) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-45338996198575284530006128125 : Int) * 70869280981301962251692639518720 + (75372760519509159513927456682071 : Int) * 221466503066568632036539498496) * (70869280981301962251692639518720 : Int) = (60864281735965068464325495682071 : Int) * 221466503066568632036539498496 * 70869280981301962251692639518720 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo)) = N3.frac (60864281735965068464325495682071) (70869280981301962251692639518720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G028082F00.g.lo = N3.frac (-229170639077) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G028082F00.g.hi = N3.frac (-229170638405) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G028082F00.l.lo = N3.frac (-215520344697) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G028082F00.l.hi = N3.frac (-431040686949) (2199023255552) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G028082F00.a.lo = N3.frac (802565762701) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G028082F00.a.hi = N3.frac (802565762703) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G028082FE.getD 0 dflt).g.lo = q11EdgeS005G028082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G028082FE.getD 0 dflt).g.lo = N3.frac (-229170639077) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G028082FE.getD 0 dflt).g.hi = q11EdgeS005G028082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G028082FE.getD 0 dflt).g.hi = N3.frac (-229170638405) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G028082FE.getD 0 dflt).l.lo = q11EdgeS005G028082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G028082FE.getD 0 dflt).l.lo = N3.frac (-215520344697) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G028082FE.getD 0 dflt).l.hi = q11EdgeS005G028082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G028082FE.getD 0 dflt).l.hi = N3.frac (-431040686949) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G028082FE.getD 0 dflt).a.lo = q11EdgeS005G028082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G028082FE.getD 0 dflt).a.lo = N3.frac (802565762701) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G028082FE.getD 0 dflt).a.hi = q11EdgeS005G028082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G028082FE.getD 0 dflt).a.hi = N3.frac (802565762703) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2204006358882300000 : Int) * (-431040686949 : Int) * (221466503066568632036539498496 : Int) = (29688012967893463119909459375 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) = N3.frac (29688012967893463119909459375) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2204006358882300000 : Int) * (-215520344697 : Int) * (110733251533284316018269749248 : Int) = (14844006568146661989130096875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) = N3.frac (14844006568146661989130096875) (110733251533284316018269749248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-623512447287389902869 : Int) * (802565762703 : Int) * (708692809813019622516926395187200 : Int) = (-500409742812018160830200072894907 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi) = N3.frac (-500409742812018160830200072894907) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-623512447287389902869 : Int) * (802565762701 : Int) * (708692809813019622516926395187200 : Int) = (-500409742810771135935625293089169 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo) = N3.frac (-500409742810771135935625293089169) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((29688012967893463119909459375 : Int) * 708692809813019622516926395187200 + (-500409742812018160830200072894907 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (-405408101314759078846489802894907 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) = N3.frac (-405408101314759078846489802894907) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((14844006568146661989130096875 : Int) * 708692809813019622516926395187200 + (-500409742810771135935625293089169 : Int) * 110733251533284316018269749248) * (708692809813019622516926395187200 : Int) = (-405408100774632499205192673089169 : Int) * 110733251533284316018269749248 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) = N3.frac (-405408100774632499205192673089169) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G028082F01.g.lo = N3.frac (-30251485023) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G028082F01.g.hi = N3.frac (-30251484211) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G028082F01.l.lo = N3.frac (140125123205) (274877906944) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G028082F01.l.hi = N3.frac (560500493343) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G028082F01.a.lo = N3.frac (1312831895873) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G028082F01.a.hi = N3.frac (1312831895875) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G028082FE.getD 1 dflt).g.lo = q11EdgeS005G028082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G028082FE.getD 1 dflt).g.lo = N3.frac (-30251485023) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G028082FE.getD 1 dflt).g.hi = q11EdgeS005G028082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G028082FE.getD 1 dflt).g.hi = N3.frac (-30251484211) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G028082FE.getD 1 dflt).l.lo = q11EdgeS005G028082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G028082FE.getD 1 dflt).l.lo = N3.frac (140125123205) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G028082FE.getD 1 dflt).l.hi = q11EdgeS005G028082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G028082FE.getD 1 dflt).l.hi = N3.frac (560500493343) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G028082FE.getD 1 dflt).a.lo = q11EdgeS005G028082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G028082FE.getD 1 dflt).a.lo = N3.frac (1312831895873) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G028082FE.getD 1 dflt).a.hi = q11EdgeS005G028082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G028082FE.getD 1 dflt).a.hi = N3.frac (1312831895875) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2204006358882300000 : Int) * (560500493343 : Int) * (110733251533284316018269749248 : Int) = (-38604582858894945627204028125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) = N3.frac (-38604582858894945627204028125) (110733251533284316018269749248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2204006358882300000 : Int) * (140125123205 : Int) * (27683312883321079004567437312 : Int) = (-9651145705718304174805359375 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) = N3.frac (-9651145705718304174805359375) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-623512447287389902869 : Int) * (1312831895875 : Int) * (28347712392520784900677055807488 : Int) = (-32742681130958603486553654870615 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi) = N3.frac (-32742681130958603486553654870615) (28347712392520784900677055807488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-623512447287389902869 : Int) * (1312831895873 : Int) * (708692809813019622516926395187200 : Int) = (-818567028272718062269266591959637 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo) = N3.frac (-818567028272718062269266591959637) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-38604582858894945627204028125 : Int) * 28347712392520784900677055807488 + (-32742681130958603486553654870615 : Int) * 110733251533284316018269749248) * (28347712392520784900677055807488 : Int) = (-42625454342835709567117886070615 : Int) * 110733251533284316018269749248 * 28347712392520784900677055807488 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) = N3.frac (-42625454342835709567117886070615) (28347712392520784900677055807488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-9651145705718304174805359375 : Int) * 708692809813019622516926395187200 + (-818567028272718062269266591959637 : Int) * 27683312883321079004567437312) * (708692809813019622516926395187200 : Int) = (-1065636358339106649144283791959637 : Int) * 27683312883321079004567437312 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) = N3.frac (-1065636358339106649144283791959637) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G028082F02.g.lo = N3.frac (796673543417) (1099511627776) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G028082F02.g.hi = N3.frac (398336771711) (549755813888) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G028082F02.l.lo = N3.frac (2118647881229) (2199023255552) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G028082F02.l.hi = N3.frac (2118647881231) (2199023255552) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G028082F02.a.lo = N3.frac (91731700287) (68719476736) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G028082F02.a.hi = N3.frac (733853602297) (549755813888) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G028082FE.getD 2 dflt).g.lo = q11EdgeS005G028082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G028082FE.getD 2 dflt).g.lo = N3.frac (796673543417) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G028082FE.getD 2 dflt).g.hi = q11EdgeS005G028082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G028082FE.getD 2 dflt).g.hi = N3.frac (398336771711) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G028082FE.getD 2 dflt).l.lo = q11EdgeS005G028082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G028082FE.getD 2 dflt).l.lo = N3.frac (2118647881229) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G028082FE.getD 2 dflt).l.hi = q11EdgeS005G028082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G028082FE.getD 2 dflt).l.hi = N3.frac (2118647881231) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G028082FE.getD 2 dflt).a.lo = q11EdgeS005G028082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G028082FE.getD 2 dflt).a.lo = N3.frac (91731700287) (68719476736) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G028082FE.getD 2 dflt).a.hi = q11EdgeS005G028082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G028082FE.getD 2 dflt).a.hi = N3.frac (733853602297) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2204006358882300000 : Int) * (2118647881231 : Int) * (221466503066568632036539498496 : Int) = (-145922293827051121634628478125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) = N3.frac (-145922293827051121634628478125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2204006358882300000 : Int) * (2118647881229 : Int) * (221466503066568632036539498496 : Int) = (-145922293826913371237198334375 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) = N3.frac (-145922293826913371237198334375) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-623512447287389902869 : Int) * (733853602297 : Int) * (354346404906509811258463197593600 : Int) = (-457566855518869406243200585290093 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi) = N3.frac (-457566855518869406243200585290093) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-623512447287389902869 : Int) * (91731700287 : Int) * (44293300613313726407307899699200 : Int) = (-57195856939780736724489149423403 : Int) * 644552355709510832200 * 68719476736 := by decide +kernel
  have hBridge590 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo) = N3.frac (-57195856939780736724489149423403) (44293300613313726407307899699200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-145922293827051121634628478125 : Int) * 354346404906509811258463197593600 + (-457566855518869406243200585290093 : Int) * 221466503066568632036539498496) * (354346404906509811258463197593600 : Int) = (-691042525642151200858606150290093 : Int) * 221466503066568632036539498496 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) = N3.frac (-691042525642151200858606150290093) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-145922293826913371237198334375 : Int) * 44293300613313726407307899699200 + (-57195856939780736724489149423403 : Int) * 221466503066568632036539498496) * (44293300613313726407307899699200 : Int) = (-86380315705163410971928816298403 : Int) * 221466503066568632036539498496 * 44293300613313726407307899699200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) = N3.frac (-86380315705163410971928816298403) (44293300613313726407307899699200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G028082F03.g.lo = N3.frac (2039477369597) (1099511627776) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G028082F03.g.hi = N3.frac (509869342401) (274877906944) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G028082F03.l.lo = N3.frac (2817178789575) (2199023255552) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G028082F03.l.hi = N3.frac (1408589394789) (1099511627776) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G028082F03.a.lo = N3.frac (192391833175) (137438953472) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G028082F03.a.hi = N3.frac (769567332701) (549755813888) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G028082FE.getD 3 dflt).g.lo = q11EdgeS005G028082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G028082FE.getD 3 dflt).g.lo = N3.frac (2039477369597) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G028082FE.getD 3 dflt).g.hi = q11EdgeS005G028082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G028082FE.getD 3 dflt).g.hi = N3.frac (509869342401) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G028082FE.getD 3 dflt).l.lo = q11EdgeS005G028082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G028082FE.getD 3 dflt).l.lo = N3.frac (2817178789575) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G028082FE.getD 3 dflt).l.hi = q11EdgeS005G028082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G028082FE.getD 3 dflt).l.hi = N3.frac (1408589394789) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G028082FE.getD 3 dflt).a.lo = q11EdgeS005G028082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G028082FE.getD 3 dflt).a.lo = N3.frac (192391833175) (137438953472) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G028082FE.getD 3 dflt).a.hi = q11EdgeS005G028082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G028082FE.getD 3 dflt).a.hi = N3.frac (769567332701) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2204006358882300000 : Int) * (1408589394789 : Int) * (110733251533284316018269749248 : Int) = (-97016874474035202858885459375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) = N3.frac (-97016874474035202858885459375) (110733251533284316018269749248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2204006358882300000 : Int) * (2817178789575 : Int) * (221466503066568632036539498496 : Int) = (-194033748947863780121625703125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) = N3.frac (-194033748947863780121625703125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-623512447287389902869 : Int) * (769567332701 : Int) * (354346404906509811258463197593600 : Int) = (-479834810964829510343095797419169 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi) = N3.frac (-479834810964829510343095797419169) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-623512447287389902869 : Int) * (192391833175 : Int) * (3543464049065098112584631975936 : Int) = (-4798348109642059978958084075163 : Int) * 644552355709510832200 * 137438953472 := by decide +kernel
  have hBridge638 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo) = N3.frac (-4798348109642059978958084075163) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-97016874474035202858885459375 : Int) * 354346404906509811258463197593600 + (-479834810964829510343095797419169 : Int) * 110733251533284316018269749248) * (354346404906509811258463197593600 : Int) = (-790288809281742159491529267419169 : Int) * 110733251533284316018269749248 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) = N3.frac (-790288809281742159491529267419169) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-194033748947863780121625703125 : Int) * 3543464049065098112584631975936 + (-4798348109642059978958084075163 : Int) * 221466503066568632036539498496) * (3543464049065098112584631975936 : Int) = (-7902888092807880460904095325163 : Int) * 221466503066568632036539498496 * 3543464049065098112584631975936 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) = N3.frac (-7902888092807880460904095325163) (3543464049065098112584631975936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G028082F04.g.lo = N3.frac (3586699122621) (1099511627776) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G028082F04.g.hi = N3.frac (3586699122687) (1099511627776) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G028082F04.l.lo = N3.frac (837664996239) (549755813888) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G028082F04.l.hi = N3.frac (418832498123) (274877906944) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G028082F04.a.lo = N3.frac (789952482547) (549755813888) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G028082F04.a.hi = N3.frac (197488120637) (137438953472) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G028082FE.getD 4 dflt).g.lo = q11EdgeS005G028082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G028082FE.getD 4 dflt).g.lo = N3.frac (3586699122621) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G028082FE.getD 4 dflt).g.hi = q11EdgeS005G028082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G028082FE.getD 4 dflt).g.hi = N3.frac (3586699122687) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G028082FE.getD 4 dflt).l.lo = q11EdgeS005G028082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G028082FE.getD 4 dflt).l.lo = N3.frac (837664996239) (549755813888) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G028082FE.getD 4 dflt).l.hi = q11EdgeS005G028082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G028082FE.getD 4 dflt).l.hi = N3.frac (418832498123) (274877906944) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G028082FE.getD 4 dflt).a.lo = q11EdgeS005G028082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G028082FE.getD 4 dflt).a.lo = N3.frac (789952482547) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G028082FE.getD 4 dflt).a.hi = q11EdgeS005G028082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G028082FE.getD 4 dflt).a.hi = N3.frac (197488120637) (137438953472) := hBridge665.trans hBridge654
  have hInt667 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2204006358882300000 : Int) * (418832498123 : Int) * (27683312883321079004567437312 : Int) = (-28847171536551593097747590625 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge671 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) = N3.frac (-28847171536551593097747590625) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2204006358882300000 : Int) * (837664996239 : Int) * (55366625766642158009134874624 : Int) = (-57694343072621059804489678125 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge676 : (q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) = N3.frac (-57694343072621059804489678125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-623512447287389902869 : Int) * (197488120637 : Int) * (88586601226627452814615799398400 : Int) = (-123136301408563160546648784407553 : Int) * 644552355709510832200 * 137438953472 := by decide +kernel
  have hBridge681 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi) = N3.frac (-123136301408563160546648784407553) (88586601226627452814615799398400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-623512447287389902869 : Int) * (789952482547 : Int) * (354346404906509811258463197593600 : Int) = (-492545205633629129739307747727343 : Int) * 644552355709510832200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo) = N3.frac (-492545205633629129739307747727343) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-28847171536551593097747590625 : Int) * 88586601226627452814615799398400 + (-123136301408563160546648784407553 : Int) * 27683312883321079004567437312) * (88586601226627452814615799398400 : Int) = (-215447250325528258459441074407553 : Int) * 27683312883321079004567437312 * 88586601226627452814615799398400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) = N3.frac (-215447250325528258459441074407553) (88586601226627452814615799398400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-57694343072621059804489678125 : Int) * 354346404906509811258463197593600 + (-492545205633629129739307747727343 : Int) * 55366625766642158009134874624) * (354346404906509811258463197593600 : Int) = (-861789001298403912488041687727343 : Int) * 55366625766642158009134874624 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) = N3.frac (-861789001298403912488041687727343) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G028082E0.g.lo = N3.frac (-25877499927) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G028082E0.g.hi = N3.frac (-6469374981) (274877906944) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G028082E0.l.lo = N3.frac (-267737672529) (549755813888) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G028082E0.l.hi = N3.frac (-1070950690079) (2199023255552) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G028082E0.a.lo = N3.frac (86200607615) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G028082E0.a.hi = N3.frac (86200607617) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2204006358882300000 : Int) * (-1070950690079 : Int) * (221466503066568632036539498496 : Int) = (73761941593234478629334428125 : Int) * 3222761778547554161 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) = N3.frac (73761941593234478629334428125) (221466503066568632036539498496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2204006358882300000 : Int) * (-267737672529 : Int) * (55366625766642158009134874624 : Int) = (18440485398945715245448021875 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) = N3.frac (18440485398945715245448021875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-623512447287389902869 : Int) * (86200607617 : Int) * (708692809813019622516926395187200 : Int) = (-53747151812935693049298411553173 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi) = N3.frac (-53747151812935693049298411553173) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-623512447287389902869 : Int) * (86200607615 : Int) * (141738561962603924503385279037440 : Int) = (-10749430362337733630944726349487 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo) = N3.frac (-10749430362337733630944726349487) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (221466503066568632036539498496 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((73761941593234478629334428125 : Int) * 708692809813019622516926395187200 + (-53747151812935693049298411553173 : Int) * 221466503066568632036539498496) * (708692809813019622516926395187200 : Int) = (182291061285414638564571758446827 : Int) * 221466503066568632036539498496 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) = N3.frac (182291061285414638564571758446827) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((18440485398945715245448021875 : Int) * 141738561962603924503385279037440 + (-10749430362337733630944726349487 : Int) * 55366625766642158009134874624) * (141738561962603924503385279037440 : Int) = (36458212258963297397402209650513 : Int) * 55366625766642158009134874624 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) = N3.frac (36458212258963297397402209650513) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G028082E2.g.lo = N3.frac (-60787121661) (274877906944) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G028082E2.g.hi = N3.frac (-15196780415) (68719476736) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G028082E2.l.lo = N3.frac (196746948489) (274877906944) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G028082E2.l.hi = N3.frac (786987793957) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G028082E2.a.lo = N3.frac (-1392743991335) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G028082E2.a.hi = N3.frac (-1392743991333) (1099511627776) := by simp only [q11EdgeS005G028082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2204006358882300000 : Int) * (786987793957 : Int) * (110733251533284316018269749248 : Int) = (-54203940695124415912945659375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge743 : (q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) = N3.frac (-54203940695124415912945659375) (110733251533284316018269749248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2204006358882300000 : Int) * (196746948489 : Int) * (27683312883321079004567437312 : Int) = (-13550985173763885178557646875 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge748 : (q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) = N3.frac (-13550985173763885178557646875) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-623512447287389902869 : Int) * (-1392743991333 : Int) * (708692809813019622516926395187200 : Int) = (868393214480846182241574247834377 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi) = N3.frac (868393214480846182241574247834377) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-623512447287389902869 : Int) * (-1392743991335 : Int) * (141738561962603924503385279037440 : Int) = (173678642896418641427229805528023 : Int) * 644552355709510832200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo) = N3.frac (173678642896418641427229805528023) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (110733251533284316018269749248 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-54203940695124415912945659375 : Int) * 708692809813019622516926395187200 + (868393214480846182241574247834377 : Int) * 110733251533284316018269749248) * (708692809813019622516926395187200 : Int) = (521487994032049920398722027834377 : Int) * 110733251533284316018269749248 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)) = N3.frac (521487994032049920398722027834377) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-13550985173763885178557646875 : Int) * 141738561962603924503385279037440 + (173678642896418641427229805528023 : Int) * 27683312883321079004567437312) * (141738561962603924503385279037440 : Int) = (104297598806747549313014653528023 : Int) * 27683312883321079004567437312 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)) = N3.frac (104297598806747549313014653528023) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((215394482539907136295452646627833 : Int) * 708692809813019622516926395187200 - (512854472762177554610410756771311 : Int) * 354346404906509811258463197593600) * (141738561962603924503385279037440 : Int) = (-16413101536472656403901092703129 : Int) * 354346404906509811258463197593600 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))) = N3.frac (-16413101536472656403901092703129) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((107697241270430624848286190765351 : Int) * 708692809813019622516926395187200 - (512854472760489728444059516965573 : Int) * 177173202453254905629231598796800) * (708692809813019622516926395187200 : Int) = (-82065507678767229050914753904169 : Int) * 177173202453254905629231598796800 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))) = N3.frac (-82065507678767229050914753904169) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-16413101536472656403901092703129 : Int) * (4429330061331372640730789969920000000000000 : Int) = (-38297236918436198275769216307301 : Int) * 93750000000 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)))) = N3.frac (-38297236918436198275769216307301) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-82065507678767229050914753904169 : Int) * (22146650306656863203653949849600000000000000 : Int) = (-191486184583790201118801092443061 : Int) * 93750000000 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)))) = N3.frac (-191486184583790201118801092443061) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 4429330061331372640730789969920000000000000 + (-38297236918436198275769216307301 : Int) * 1) * (4429330061331372640730789969920000000000000 : Int) = (-38297236918436198275769216307301 : Int) * 1 * 4429330061331372640730789969920000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) = N3.frac (-38297236918436198275769216307301) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 22146650306656863203653949849600000000000000 + (-191486184583790201118801092443061 : Int) * 1) * (22146650306656863203653949849600000000000000 : Int) = (-191486184583790201118801092443061 : Int) * 1 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) = N3.frac (-191486184583790201118801092443061) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((512854472760489728444059516965573 : Int) * 708692809813019622516926395187200 - (567956957678589887170292577651099 : Int) * 708692809813019622516926395187200) * (354346404906509811258463197593600 : Int) = (-27551242459050079363116530342763 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))) = N3.frac (-27551242459050079363116530342763) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (14173856196260392450338527903744 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((512854472762177554610410756771311 : Int) * 708692809813019622516926395187200 - (567956957676902061003941337845361 : Int) * 708692809813019622516926395187200) * (14173856196260392450338527903744 : Int) = (-1102049698294490127870611621481 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))) = N3.frac (-1102049698294490127870611621481) (14173856196260392450338527903744) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-27551242459050079363116530342763 : Int) * (1 : Int) = (0 : Int) * 1 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (14173856196260392450338527903744 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1102049698294490127870611621481 : Int) * (1 : Int) = (0 : Int) * 1 * 14173856196260392450338527903744 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-38297236918436198275769216307301 : Int) * 1 + (0 : Int) * 4429330061331372640730789969920000000000000) * (4429330061331372640730789969920000000000000 : Int) = (-38297236918436198275769216307301 : Int) * 4429330061331372640730789969920000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) = N3.frac (-38297236918436198275769216307301) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-191486184583790201118801092443061 : Int) * 1 + (0 : Int) * 22146650306656863203653949849600000000000000) * (22146650306656863203653949849600000000000000 : Int) = (-191486184583790201118801092443061 : Int) * 22146650306656863203653949849600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) = N3.frac (-191486184583790201118801092443061) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((567956957676902061003941337845361 : Int) * 28347712392520784900677055807488 - (24061551909758665992295586981001 : Int) * 708692809813019622516926395187200) * (44293300613313726407307899699200 : Int) = (-2098865004191536800215521042479 : Int) * 708692809813019622516926395187200 * 28347712392520784900677055807488 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))) = N3.frac (-2098865004191536800215521042479) (44293300613313726407307899699200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((567956957678589887170292577651099 : Int) * 708692809813019622516926395187200 - (601538797636045717142911574719287 : Int) * 708692809813019622516926395187200) * (177173202453254905629231598796800 : Int) = (-8395459989363957493154749267047 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))) = N3.frac (-8395459989363957493154749267047) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (221466503066568632036539498496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-2098865004191536800215521042479 : Int) * (221466503066568632036539498496000000000000 : Int) = (-3014044482920143632896032650252286173729 : Int) * 15000000000 * 44293300613313726407307899699200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)))) = N3.frac (-3014044482920143632896032650252286173729) (221466503066568632036539498496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (885866012266274528146157993984000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-8395459989363957493154749267047 : Int) * (885866012266274528146157993984000000000000 : Int) = (-12056177892330059589695393338004115848297 : Int) * 15000000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)))) = N3.frac (-12056177892330059589695393338004115848297) (885866012266274528146157993984000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (221466503066568632036539498496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-38297236918436198275769216307301 : Int) * 221466503066568632036539498496000000000000 + (-3014044482920143632896032650252286173729 : Int) * 4429330061331372640730789969920000000000000) * (4429330061331372640730789969920000000000000 : Int) = (-60280889696700109576356851280814939781881 : Int) * 4429330061331372640730789969920000000000000 * 221466503066568632036539498496000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) = N3.frac (-60280889696700109576356851280814939781881) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (885866012266274528146157993984000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-191486184583790201118801092443061 : Int) * 885866012266274528146157993984000000000000 + (-12056177892330059589695393338004115848297 : Int) * 22146650306656863203653949849600000000000000) * (11073325153328431601826974924800000000000000 : Int) = (-150702223749868837163087517284451994325243 : Int) * 22146650306656863203653949849600000000000000 * 885866012266274528146157993984000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) = N3.frac (-150702223749868837163087517284451994325243) (11073325153328431601826974924800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((601538797636045717142911574719287 : Int) * 708692809813019622516926395187200 - (619282949383721651333320621259979 : Int) * 708692809813019622516926395187200) * (177173202453254905629231598796800 : Int) = (-4436037936918983547602261635173 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))) = N3.frac (-4436037936918983547602261635173) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (11073325153328431601826974924800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((24061551909758665992295586981001 : Int) * 708692809813019622516926395187200 - (619282949382033825166969381454241 : Int) * 28347712392520784900677055807488) * (11073325153328431601826974924800 : Int) = (-277252369344799614993432920769 : Int) * 28347712392520784900677055807488 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))) = N3.frac (-277252369344799614993432920769) (11073325153328431601826974924800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-4436037936918983547602261635173 : Int) * (22146650306656863203653949849600000000000000 : Int) = (-305996617134608384043734031968573655062839 : Int) * 375000000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)))) = N3.frac (-305996617134608384043734031968573655062839) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (11073325153328431601826974924800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (1384165644166053950228371865600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-277252369344799614993432920769 : Int) * (1384165644166053950228371865600000000000000 : Int) = (-19124788452775827704557806880851163044267 : Int) * 375000000000 * 11073325153328431601826974924800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)))) = N3.frac (-19124788452775827704557806880851163044267) (1384165644166053950228371865600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-60280889696700109576356851280814939781881 : Int) * 22146650306656863203653949849600000000000000 + (-305996617134608384043734031968573655062839 : Int) * 4429330061331372640730789969920000000000000) * (5536662576664215800913487462400000000000000 : Int) = (-151850266404527232981379572093162088493061 : Int) * 4429330061331372640730789969920000000000000 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) = N3.frac (-151850266404527232981379572093162088493061) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (1384165644166053950228371865600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-150702223749868837163087517284451994325243 : Int) * 1384165644166053950228371865600000000000000 + (-19124788452775827704557806880851163044267 : Int) * 11073325153328431601826974924800000000000000) * (11073325153328431601826974924800000000000000 : Int) = (-303700531372075458799549972331261298679379 : Int) * 11073325153328431601826974924800000000000000 * 1384165644166053950228371865600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) = N3.frac (-303700531372075458799549972331261298679379) (11073325153328431601826974924800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (22146650306656863203653949849600 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((619282949382033825166969381454241 : Int) * 708692809813019622516926395187200 - (625873528485029053950622490744193 : Int) * 708692809813019622516926395187200) * (22146650306656863203653949849600 : Int) = (-205955596968600899489159665311 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))) = N3.frac (-205955596968600899489159665311) (22146650306656863203653949849600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((619282949383721651333320621259979 : Int) * 141738561962603924503385279037440 - (125174705696668245556854250187691 : Int) * 708692809813019622516926395187200) * (177173202453254905629231598796800 : Int) = (-1647644774904894112737657419619 : Int) * 708692809813019622516926395187200 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))) = N3.frac (-1647644774904894112737657419619) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (22146650306656863203653949849600 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (55366625766642158009134874624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-205955596968600899489159665311 : Int) * (55366625766642158009134874624000000000000 : Int) = (-358162538694857983076185482202115892769 : Int) * 7500000000 * 22146650306656863203653949849600 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)))) = N3.frac (-358162538694857983076185482202115892769) (55366625766642158009134874624000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (442933006133137264073078996992000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1647644774904894112737657419619 : Int) * (442933006133137264073078996992000000000000 : Int) = (-2865300308091275429253362781712470532701 : Int) * 7500000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)))) = N3.frac (-2865300308091275429253362781712470532701) (442933006133137264073078996992000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (55366625766642158009134874624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-151850266404527232981379572093162088493061 : Int) * 55366625766642158009134874624000000000000 + (-358162538694857983076185482202115892769 : Int) * 5536662576664215800913487462400000000000000) * (5536662576664215800913487462400000000000000 : Int) = (-187666520274013031288998120313373677769961 : Int) * 5536662576664215800913487462400000000000000 * 55366625766642158009134874624000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) = N3.frac (-187666520274013031288998120313373677769961) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (442933006133137264073078996992000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1384165644166053950228371865600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-303700531372075458799549972331261298679379 : Int) * 442933006133137264073078996992000000000000 + (-2865300308091275429253362781712470532701 : Int) * 11073325153328431601826974924800000000000000) * (1384165644166053950228371865600000000000000 : Int) = (-46916629884294668066360505234259132749613 : Int) * 11073325153328431601826974924800000000000000 * 442933006133137264073078996992000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) = N3.frac (-46916629884294668066360505234259132749613) (1384165644166053950228371865600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (8858660122662745281461579939840 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((125174705696668245556854250187691 : Int) * 141738561962603924503385279037440 - (124957053442875713503981662276123 : Int) * 141738561962603924503385279037440) * (8858660122662745281461579939840 : Int) = (13603265862033253304536744473 : Int) * 141738561962603924503385279037440 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))) = N3.frac (13603265862033253304536744473) (8858660122662745281461579939840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((625873528485029053950622490744193 : Int) * 708692809813019622516926395187200 - (624785267211147936902339461574877 : Int) * 708692809813019622516926395187200) * (177173202453254905629231598796800 : Int) = (272065318470279262070757292329 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))) = N3.frac (272065318470279262070757292329) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (8858660122662745281461579939840 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (276833128833210790045674373120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (13603265862033253304536744473 : Int) * (276833128833210790045674373120000000000000 : Int) = (364634188047415163093747251672902962721 : Int) * 93750000000 * 8858660122662745281461579939840 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)))) = N3.frac (364634188047415163093747251672902962721) (276833128833210790045674373120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (272065318470279262070757292329 : Int) * (5536662576664215800913487462400000000000000 : Int) = (7292683793907989451212958888592750285233 : Int) * 93750000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)))) = N3.frac (7292683793907989451212958888592750285233) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (276833128833210790045674373120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-187666520274013031288998120313373677769961 : Int) * 276833128833210790045674373120000000000000 + (364634188047415163093747251672902962721 : Int) * 5536662576664215800913487462400000000000000) * (5536662576664215800913487462400000000000000 : Int) = (-180373836513064728027123175279915618515541 : Int) * 5536662576664215800913487462400000000000000 * 276833128833210790045674373120000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) = N3.frac (-180373836513064728027123175279915618515541) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1384165644166053950228371865600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-46916629884294668066360505234259132749613 : Int) * 5536662576664215800913487462400000000000000 + (7292683793907989451212958888592750285233 : Int) * 1384165644166053950228371865600000000000000) * (5536662576664215800913487462400000000000000 : Int) = (-180373835743270682814229062048443780713219 : Int) * 1384165644166053950228371865600000000000000 * 5536662576664215800913487462400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) = N3.frac (-180373835743270682814229062048443780713219) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((624785267211147936902339461574877 : Int) * 177173202453254905629231598796800 - (154618586978213516898764803880883 : Int) * 708692809813019622516926395187200) * (141738561962603924503385279037440 : Int) = (1262183859658773861456049210269 : Int) * 708692809813019622516926395187200 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))) = N3.frac (1262183859658773861456049210269) (141738561962603924503385279037440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((124957053442875713503981662276123 : Int) * 354346404906509811258463197593600 - (309237173953709715309304032858897 : Int) * 141738561962603924503385279037440) * (708692809813019622516926395187200 : Int) = (6310919306959136901300245662821 : Int) * 141738561962603924503385279037440 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))) = N3.frac (6310919306959136901300245662821) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (1262183859658773861456049210269 : Int) * (4429330061331372640730789969920000000000000 : Int) = (39443245613915955217281946533754233596577 : Int) * 93750000000 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)))) = N3.frac (39443245613915955217281946533754233596577) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (6310919306959136901300245662821 : Int) * (22146650306656863203653949849600000000000000 : Int) = (197216228340369388396646297996056168112393 : Int) * 93750000000 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)))) = N3.frac (197216228340369388396646297996056168112393) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-180373836513064728027123175279915618515541 : Int) * 4429330061331372640730789969920000000000000 + (39443245613915955217281946533754233596577 : Int) * 5536662576664215800913487462400000000000000) * (22146650306656863203653949849600000000000000 : Int) = (-524279117982679136022082968450891306079279 : Int) * 5536662576664215800913487462400000000000000 * 4429330061331372640730789969920000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) = N3.frac (-524279117982679136022082968450891306079279) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-180373835743270682814229062048443780713219 : Int) * 22146650306656863203653949849600000000000000 + (197216228340369388396646297996056168112393 : Int) * 5536662576664215800913487462400000000000000) * (22146650306656863203653949849600000000000000 : Int) = (-524279114632713342860269950197718954740483 : Int) * 5536662576664215800913487462400000000000000 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) = N3.frac (-524279114632713342860269950197718954740483) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((309237173953709715309304032858897 : Int) * 70869280981301962251692639518720 - (60864281735965068464325495682071 : Int) * 354346404906509811258463197593600) * (177173202453254905629231598796800 : Int) = (2457882636942186493838277224271 : Int) * 354346404906509811258463197593600 * 70869280981301962251692639518720 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) = N3.frac (2457882636942186493838277224271) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (8858660122662745281461579939840 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((154618586978213516898764803880883 : Int) * 177173202453254905629231598796800 - (152160704339490714619225929253743 : Int) * 177173202453254905629231598796800) * (8858660122662745281461579939840 : Int) = (122894131936140113976943731357 : Int) * 177173202453254905629231598796800 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) = N3.frac (122894131936140113976943731357) (8858660122662745281461579939840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (2457882636942186493838277224271 : Int) * (5536662576664215800913487462400000000000000 : Int) = (76808832403624033720132101093855990925243 : Int) * 93750000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo)))) = N3.frac (76808832403624033720132101093855990925243) (5536662576664215800913487462400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (8858660122662745281461579939840 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (276833128833210790045674373120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (122894131936140113976943731357 : Int) * (276833128833210790045674373120000000000000 : Int) = (3840441622963413851134111566913935422881 : Int) * 93750000000 * 8858660122662745281461579939840 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi)))) = N3.frac (3840441622963413851134111566913935422881) (276833128833210790045674373120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (5536662576664215800913487462400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-524279117982679136022082968450891306079279 : Int) * 5536662576664215800913487462400000000000000 + (76808832403624033720132101093855990925243 : Int) * 22146650306656863203653949849600000000000000) * (22146650306656863203653949849600000000000000 : Int) = (-217043788368183001141554564075467342378307 : Int) * 22146650306656863203653949849600000000000000 * 5536662576664215800913487462400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))))) = N3.frac (-217043788368183001141554564075467342378307) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (276833128833210790045674373120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-524279114632713342860269950197718954740483 : Int) * 276833128833210790045674373120000000000000 + (3840441622963413851134111566913935422881 : Int) * 22146650306656863203653949849600000000000000) * (22146650306656863203653949849600000000000000 : Int) = (-217043784795640234769541024844604120910003 : Int) * 22146650306656863203653949849600000000000000 * 276833128833210790045674373120000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))))) = N3.frac (-217043784795640234769541024844604120910003) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-42625454342835709567117886070615 : Int) * 708692809813019622516926395187200 - (-405408100774632499205192673089169 : Int) * 28347712392520784900677055807488) * (354346404906509811258463197593600 : Int) = (-330114128898130119986377239338103 : Int) * 28347712392520784900677055807488 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))) = N3.frac (-330114128898130119986377239338103) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1065636358339106649144283791959637 : Int) * 708692809813019622516926395187200 - (-405408101314759078846489802894907 : Int) * 708692809813019622516926395187200) * (70869280981301962251692639518720 : Int) = (-66022825702434757029779398906473 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))) = N3.frac (-66022825702434757029779398906473) (70869280981301962251692639518720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-330114128898130119986377239338103 : Int) * (22146650306656863203653949849600000000000000 : Int) = (-16055556303498529791243346538873724759286491 : Int) * 187500000000 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)))) = N3.frac (-16055556303498529791243346538873724759286491) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-66022825702434757029779398906473 : Int) * (4429330061331372640730789969920000000000000 : Int) = (-3211111256945402144983319764905306799413381 : Int) * 187500000000 * 70869280981301962251692639518720 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)))) = N3.frac (-3211111256945402144983319764905306799413381) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 22146650306656863203653949849600000000000000 + (-16055556303498529791243346538873724759286491 : Int) * 1) * (22146650306656863203653949849600000000000000 : Int) = (-16055556303498529791243346538873724759286491 : Int) * 1 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) = N3.frac (-16055556303498529791243346538873724759286491) (22146650306656863203653949849600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 4429330061331372640730789969920000000000000 + (-3211111256945402144983319764905306799413381 : Int) * 1) * (4429330061331372640730789969920000000000000 : Int) = (-3211111256945402144983319764905306799413381 : Int) * 1 * 4429330061331372640730789969920000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) = N3.frac (-3211111256945402144983319764905306799413381) (4429330061331372640730789969920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-691042525642151200858606150290093 : Int) * 708692809813019622516926395187200 - (-1065636358339106649144283791959637 : Int) * 354346404906509811258463197593600) * (708692809813019622516926395187200 : Int) = (-316448692945195752572928508620549 : Int) * 354346404906509811258463197593600 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))) = N3.frac (-316448692945195752572928508620549) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (28347712392520784900677055807488 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-86380315705163410971928816298403 : Int) * 28347712392520784900677055807488 - (-42625454342835709567117886070615 : Int) * 44293300613313726407307899699200) * (708692809813019622516926395187200 : Int) = (-316448692711721836372913909009073 : Int) * 44293300613313726407307899699200 * 28347712392520784900677055807488 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))) = N3.frac (-316448692711721836372913909009073) (708692809813019622516926395187200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-316448692945195752572928508620549 : Int) * (70869280981301962251692639518720000000000000 : Int) = (-6878314821916951174633054078502858722507323 : Int) * 300000000000 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)))) = N3.frac (-6878314821916951174633054078502858722507323) (70869280981301962251692639518720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-316448692711721836372913909009073 : Int) * (70869280981301962251692639518720000000000000 : Int) = (-6878314816842172437570373171258905037187471 : Int) * 300000000000 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)))) = N3.frac (-6878314816842172437570373171258905037187471) (70869280981301962251692639518720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-16055556303498529791243346538873724759286491 : Int) * 70869280981301962251692639518720000000000000 + (-6878314821916951174633054078502858722507323 : Int) * 22146650306656863203653949849600000000000000) * (354346404906509811258463197593600000000000000 : Int) = (-291280474965561232533058815014493889761120471 : Int) * 22146650306656863203653949849600000000000000 * 70869280981301962251692639518720000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) = N3.frac (-291280474965561232533058815014493889761120471) (354346404906509811258463197593600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (4429330061331372640730789969920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-3211111256945402144983319764905306799413381 : Int) * 70869280981301962251692639518720000000000000 + (-6878314816842172437570373171258905037187471 : Int) * 4429330061331372640730789969920000000000000) * (70869280981301962251692639518720000000000000 : Int) = (-58256094927968606757303489409743813827801567 : Int) * 4429330061331372640730789969920000000000000 * 70869280981301962251692639518720000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) = N3.frac (-58256094927968606757303489409743813827801567) (70869280981301962251692639518720000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-790288809281742159491529267419169 : Int) * 44293300613313726407307899699200 - (-86380315705163410971928816298403 : Int) * 354346404906509811258463197593600) * (70869280981301962251692639518720 : Int) = (-19849256728086974343219747406389 : Int) * 354346404906509811258463197593600 * 44293300613313726407307899699200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))) = N3.frac (-19849256728086974343219747406389) (70869280981301962251692639518720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-7902888092807880460904095325163 : Int) * 354346404906509811258463197593600 - (-691042525642151200858606150290093 : Int) * 3543464049065098112584631975936) * (354346404906509811258463197593600 : Int) = (-99246283638636845231803382226207 : Int) * 3543464049065098112584631975936 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))) = N3.frac (-99246283638636845231803382226207) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (35434640490650981125846319759360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-19849256728086974343219747406389 : Int) * (35434640490650981125846319759360000000000000 : Int) = (-44247538105815678135697798240310640605121 : Int) * 500000000000 * 70869280981301962251692639518720 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)))) = N3.frac (-44247538105815678135697798240310640605121) (35434640490650981125846319759360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (177173202453254905629231598796800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-99246283638636845231803382226207 : Int) * (177173202453254905629231598796800000000000000 : Int) = (-221237690525070268537242841516443799081923 : Int) * 500000000000 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)))) = N3.frac (-221237690525070268537242841516443799081923) (177173202453254905629231598796800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (35434640490650981125846319759360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-291280474965561232533058815014493889761120471 : Int) * 35434640490650981125846319759360000000000000 + (-44247538105815678135697798240310640605121 : Int) * 354346404906509811258463197593600000000000000) * (354346404906509811258463197593600000000000000 : Int) = (-291722950346619389314415792996896996167171681 : Int) * 354346404906509811258463197593600000000000000 * 35434640490650981125846319759360000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))))) = N3.frac (-291722950346619389314415792996896996167171681) (354346404906509811258463197593600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (70869280981301962251692639518720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (177173202453254905629231598796800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-58256094927968606757303489409743813827801567 : Int) * 177173202453254905629231598796800000000000000 + (-221237690525070268537242841516443799081923 : Int) * 70869280981301962251692639518720000000000000) * (354346404906509811258463197593600000000000000 : Int) = (-291722950020893174323591932731751956737171681 : Int) * 70869280981301962251692639518720000000000000 * 177173202453254905629231598796800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))))) = N3.frac (-291722950020893174323591932731751956737171681) (354346404906509811258463197593600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (3543464049065098112584631975936 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-215447250325528258459441074407553 : Int) * 3543464049065098112584631975936 - (-7902888092807880460904095325163 : Int) * 88586601226627452814615799398400) * (44293300613313726407307899699200 : Int) = (-8937524002665623468419345639239 : Int) * 88586601226627452814615799398400 * 3543464049065098112584631975936 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo))) = N3.frac (-8937524002665623468419345639239) (44293300613313726407307899699200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-861789001298403912488041687727343 : Int) * 354346404906509811258463197593600 - (-790288809281742159491529267419169 : Int) * 354346404906509811258463197593600) * (177173202453254905629231598796800 : Int) = (-35750096008330876498256210154087 : Int) * 354346404906509811258463197593600 * 354346404906509811258463197593600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi))) = N3.frac (-35750096008330876498256210154087) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-8937524002665623468419345639239 : Int) * (1 : Int) = (0 : Int) * 1 * 44293300613313726407307899699200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-35750096008330876498256210154087 : Int) * (1 : Int) = (0 : Int) * 1 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-291722950346619389314415792996896996167171681 : Int) * 1 + (0 : Int) * 354346404906509811258463197593600000000000000) * (354346404906509811258463197593600000000000000 : Int) = (-291722950346619389314415792996896996167171681 : Int) * 354346404906509811258463197593600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo))))) = N3.frac (-291722950346619389314415792996896996167171681) (354346404906509811258463197593600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-291722950020893174323591932731751956737171681 : Int) * 1 + (0 : Int) * 354346404906509811258463197593600000000000000) * (354346404906509811258463197593600000000000000 : Int) = (-291722950020893174323591932731751956737171681 : Int) * 354346404906509811258463197593600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi))))) = N3.frac (-291722950020893174323591932731751956737171681) (354346404906509811258463197593600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (70869280981301962251692639518720 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((215394482539907136295452646627833 : Int) * 70869280981301962251692639518720 - (60864281735965068464325495682071 : Int) * 354346404906509811258463197593600) * (177173202453254905629231598796800 : Int) = (-44463463069959103013087415891261 : Int) * 354346404906509811258463197593600 * 70869280981301962251692639518720 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) = N3.frac (-44463463069959103013087415891261) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (22146650306656863203653949849600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((107697241270430624848286190765351 : Int) * 177173202453254905629231598796800 - (152160704339490714619225929253743 : Int) * 177173202453254905629231598796800) * (22146650306656863203653949849600 : Int) = (-5557932883632511221367467311049 : Int) * 177173202453254905629231598796800 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) = N3.frac (-5557932883632511221367467311049) (22146650306656863203653949849600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((182291061285414638564571758446827 : Int) * 141738561962603924503385279037440 - (104297598806747549313014653528023 : Int) * 708692809813019622516926395187200) * (88586601226627452814615799398400 : Int) = (-42399616593540388500062688649161 : Int) * 708692809813019622516926395187200 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo))) = N3.frac (-42399616593540388500062688649161) (88586601226627452814615799398400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((36458212258963297397402209650513 : Int) * 708692809813019622516926395187200 - (521487994032049920398722027834377 : Int) * 141738561962603924503385279037440) * (177173202453254905629231598796800 : Int) = (-84799233184308358352927744895453 : Int) * 141738561962603924503385279037440 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi))) = N3.frac (-84799233184308358352927744895453) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (88586601226627452814615799398400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-44463463069959103013087415891261 : Int) * 88586601226627452814615799398400 + (-42399616593540388500062688649161 : Int) * 177173202453254905629231598796800) * (177173202453254905629231598796800 : Int) = (-129262696257039880013212793189583 : Int) * 177173202453254905629231598796800 * 88586601226627452814615799398400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) = N3.frac (-129262696257039880013212793189583) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (22146650306656863203653949849600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (35434640490650981125846319759360 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-5557932883632511221367467311049 : Int) * 177173202453254905629231598796800 + (-84799233184308358352927744895453 : Int) * 22146650306656863203653949849600) * (35434640490650981125846319759360 : Int) = (-25852539250673689624773496676769 : Int) * 22146650306656863203653949849600 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) = N3.frac (-25852539250673689624773496676769) (35434640490650981125846319759360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2112069159188925094952960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2204006358882300000 : Int) * (157148464642155793327314923 : Int) * (2112069159188925094952960000000000000000 : Int) = (-3463562153599016536737101218129703905629 : Int) * 3222761778547554161 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-3463562153599016536737101218129703905629) (2112069159188925094952960000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (16896553273511400759623680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2204006358882300000 : Int) * (1257187716482548928405104471 : Int) * (16896553273511400759623680000000000000000 : Int) = (-27708497214362559565034899732700502927633 : Int) * 3222761778547554161 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-27708497214362559565034899732700502927633) (16896553273511400759623680000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (141738561962603924503385279037440 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-405408101314759078846489802894907 : Int) * 141738561962603924503385279037440 - (36458212258963297397402209650513 : Int) * 708692809813019622516926395187200) * (44293300613313726407307899699200 : Int) = (-36731197663098472864593803196717 : Int) * 708692809813019622516926395187200 * 141738561962603924503385279037440 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo))) = N3.frac (-36731197663098472864593803196717) (44293300613313726407307899699200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (708692809813019622516926395187200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-405408100774632499205192673089169 : Int) * 708692809813019622516926395187200 - (182291061285414638564571758446827 : Int) * 708692809813019622516926395187200) * (177173202453254905629231598796800 : Int) = (-146924790515011784442441107883999 : Int) * 708692809813019622516926395187200 * 708692809813019622516926395187200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi))) = N3.frac (-146924790515011784442441107883999) (177173202453254905629231598796800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2112069159188925094952960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (44293300613313726407307899699200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (270344852376182412153978880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-3463562153599016536737101218129703905629 : Int) * 44293300613313726407307899699200 + (-36731197663098472864593803196717 : Int) * 2112069159188925094952960000000000000000) * (270344852376182412153978880000000000000000 : Int) = (-667525394522359131745035743009939258123637 : Int) * 2112069159188925094952960000000000000000 * 44293300613313726407307899699200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) = N3.frac (-667525394522359131745035743009939258123637) (270344852376182412153978880000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (16896553273511400759623680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-27708497214362559565034899732700502927633 : Int) * 177173202453254905629231598796800 + (-146924790515011784442441107883999 : Int) * 16896553273511400759623680000000000000000) * (1081379409504729648615915520000000000000000 : Int) = (-2670101576327430035565804798005130771352887 : Int) * 16896553273511400759623680000000000000000 * 177173202453254905629231598796800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) = N3.frac (-2670101576327430035565804798005130771352887) (1081379409504729648615915520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (270344852376182412153978880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (270344852376182412153978880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-667525394522359131745035743009939258123637 : Int) * 1 + (0 : Int) * 270344852376182412153978880000000000000000) * (270344852376182412153978880000000000000000 : Int) = (-667525394522359131745035743009939258123637 : Int) * 270344852376182412153978880000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat)) = N3.frac (-667525394522359131745035743009939258123637) (270344852376182412153978880000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-2670101576327430035565804798005130771352887 : Int) * 1 + (0 : Int) * 1081379409504729648615915520000000000000000) * (1081379409504729648615915520000000000000000 : Int) = (-2670101576327430035565804798005130771352887 : Int) * 1081379409504729648615915520000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat)) = N3.frac (-2670101576327430035565804798005130771352887) (1081379409504729648615915520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (177173202453254905629231598796800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (67586213094045603038494720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-129262696257039880013212793189583 : Int) * 1081379409504729648615915520000000000000000 - (-2670101576327430035565804798005130771352887 : Int) * 177173202453254905629231598796800) * (67586213094045603038494720000000000000000 : Int) = (117571543124559881978564706770163583976157 : Int) * 177173202453254905629231598796800 * 1081379409504729648615915520000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat))) = N3.frac (117571543124559881978564706770163583976157) (67586213094045603038494720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (35434640490650981125846319759360 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (270344852376182412153978880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-25852539250673689624773496676769 : Int) * 270344852376182412153978880000000000000000 - (-667525394522359131745035743009939258123637 : Int) * 35434640490650981125846319759360) * (1081379409504729648615915520000000000000000 : Int) = (1881144691777373244974115851777031202416423 : Int) * 35434640490650981125846319759360 * 270344852376182412153978880000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat))) = N3.frac (1881144691777373244974115851777031202416423) (1081379409504729648615915520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-217043788368183001141554564075467342378307 : Int) * (11073325153328431601826974924800000000000000 : Int) = (-217043788368183001141554564075467342378307 : Int) * 1 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo)))))) = N3.frac (-217043788368183001141554564075467342378307) (11073325153328431601826974924800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (22146650306656863203653949849600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-217043784795640234769541024844604120910003 : Int) * (11073325153328431601826974924800000000000000 : Int) = (-217043784795640234769541024844604120910003 : Int) * 1 * 22146650306656863203653949849600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi)))))) = N3.frac (-217043784795640234769541024844604120910003) (11073325153328431601826974924800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (67586213094045603038494720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (276833128833210790045674373120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((117571543124559881978564706770163583976157 : Int) * 11073325153328431601826974924800000000000000 - (-217043784795640234769541024844604120910003 : Int) * 67586213094045603038494720000000000000000) * (276833128833210790045674373120000000000000000 : Int) = (486999135258088282453439564551705142989089147 : Int) * 67586213094045603038494720000000000000000 * 11073325153328431601826974924800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))))))) = N3.frac (486999135258088282453439564551705142989089147) (276833128833210790045674373120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1081379409504729648615915520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (11073325153328431601826974924800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (276833128833210790045674373120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1881144691777373244974115851777031202416423 : Int) * 11073325153328431601826974924800000000000000 - (-217043788368183001141554564075467342378307 : Int) * 1081379409504729648615915520000000000000000) * (276833128833210790045674373120000000000000000 : Int) = (486999135804212125741912522156806671378061963 : Int) * 1081379409504729648615915520000000000000000 * 11073325153328431601826974924800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))))))) = N3.frac (486999135804212125741912522156806671378061963) (276833128833210790045674373120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (276833128833210790045674373120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((486999135258088282453439564551705142989089147 : Int) * 354346404906509811258463197593600000000000000 - (-291722950020893174323591932731751956737171681 : Int) * 276833128833210790045674373120000000000000000) * (8858660122662745281461579939840000000000000000 : Int) = (22877046078781154396599864383948363494080144729 : Int) * 276833128833210790045674373120000000000000000 * 354346404906509811258463197593600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)))))) = N3.frac (22877046078781154396599864383948363494080144729) (8858660122662745281461579939840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (276833128833210790045674373120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (354346404906509811258463197593600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((486999135804212125741912522156806671378061963 : Int) * 354346404906509811258463197593600000000000000 - (-291722950346619389314415792996896996167171681 : Int) * 276833128833210790045674373120000000000000000) * (8858660122662745281461579939840000000000000000 : Int) = (22877046104400272756601595533940238388277274841 : Int) * 276833128833210790045674373120000000000000000 * 354346404906509811258463197593600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)))))) = N3.frac (22877046104400272756601595533940238388277274841) (8858660122662745281461579939840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (87521913725 : Int) * (549755813888 : Int) = (87521913725 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G028082FS48.d.lo) = N3.frac (87521913725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (87521914591 : Int) * (549755813888 : Int) = (87521914591 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G028082FS48.d.hi) = N3.frac (87521914591) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((22877046078781154396599864383948363494080144729 : Int) * 549755813888 - (87521914591 : Int) * 8858660122662745281461579939840000000000000000) * (8858660122662745281461579939840000000000000000 : Int) = (21466734673135262940044921068193363494080144729 : Int) * 8858660122662745281461579939840000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G028082FS48.d.hi)) = N3.frac (21466734673135262940044921068193363494080144729) (8858660122662745281461579939840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((22877046104400272756601595533940238388277274841 : Int) * 549755813888 - (87521913725 : Int) * 8858660122662745281461579939840000000000000000) * (8858660122662745281461579939840000000000000000 : Int) = (21466734712708939801157561735315238388277274841 : Int) * 8858660122662745281461579939840000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G028082FS48.d.lo)) = N3.frac (21466734712708939801157561735315238388277274841) (8858660122662745281461579939840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G028082D.lo = N3.frac (21466734673135262940044921068193363494080144729) (8858660122662745281461579939840000000000000000) := by simp only [q11EdgeS005G028082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G028082D.hi = N3.frac (21466734712708939801157561735315238388277274841) (8858660122662745281461579939840000000000000000) := by simp only [q11EdgeS005G028082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (21466734673135262940044921068193363494080144729 : Int) * 8858660122662745281461579939840000000000000000 = (21466734673135262940044921068193363494080144729 : Int) * 8858660122662745281461579939840000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.lo)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G028082FS48.d.hi)) = q11EdgeS005G028082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (8858660122662745281461579939840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (21466734712708939801157561735315238388277274841 : Int) * 8858660122662745281461579939840000000000000000 = (21466734712708939801157561735315238388277274841 : Int) * 8858660122662745281461579939840000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E2.l.hi) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E2.a.hi)))) - (((q11EdgeS005G028082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * q11EdgeS005G028082E0.l.lo) + (q11EdgeS005G028082Yp * q11EdgeS005G028082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 0 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 5 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 6 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 7 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082PE.getD 8 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 0 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 1 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 2 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 4 dflt).l.hi) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G028082Xp * (q11EdgeS005G028082FE.getD 3 dflt).l.lo) + (q11EdgeS005G028082Yp * (q11EdgeS005G028082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G028082FS48.d.lo)) = q11EdgeS005G028082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G028082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S = q11EdgeS005G028082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S q11EdgeS005G028082X q11EdgeS005G028082Y q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 q11EdgeS005G028082W
    q11EdgeS005G028082X_exact q11EdgeS005G028082Y_exact q11EdgeS005G028082PE_exact q11EdgeS005G028082FE_exact q11EdgeS005G028082E0_exact q11EdgeS005G028082E2_exact q11LiteralS005G028082FS48_exact q11EdgeS005G028082WCore_exact
theorem q11EdgeS005G028082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S = (q11EdgeS005G028082W, q11EdgeS005G028082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G028082C q11LiteralS005G028082S q11EdgeS005G028082X q11EdgeS005G028082Y q11EdgeS005G028082Xp q11EdgeS005G028082Yp q11EdgeS005G028082PE q11EdgeS005G028082FE q11EdgeS005G028082E0 q11EdgeS005G028082E2 q11LiteralS005G028082FS48 q11EdgeS005G028082W q11EdgeS005G028082D
    q11EdgeS005G028082X_exact q11EdgeS005G028082Y_exact q11EdgeS005G028082Xp_exact q11EdgeS005G028082Yp_exact q11EdgeS005G028082PE_exact q11EdgeS005G028082FE_exact q11EdgeS005G028082E0_exact q11EdgeS005G028082E2_exact q11LiteralS005G028082FS48_exact q11EdgeS005G028082WCore_exact q11EdgeS005G028082DCore_exact
def q11EdgeS005G028082TAtanMagnitude : Rat := ((1724169881 : Rat) / 500000000)
def q11EdgeS005G028082TAtanReduced : Rat := ((500000000 : Rat) / 1724169881)
def q11EdgeS005G028082TAtanRatio : Rat := ((275830119 : Rat) / 7396679524)
def q11EdgeS005G028082TAtanDown : Rat := ((5125246101 : Rat) / 137438953472)
def q11EdgeS005G028082TAtanUp : Rat := ((41001968809 : Rat) / 1099511627776)
def q11EdgeS005G028082TAtanIndex : Nat := 1
theorem q11EdgeS005G028082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G028082T = q11EdgeS005G028082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G028082T = N3.frac (1724169881) (500000000) := by simp only [q11LiteralS005G028082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (1724169881 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G028082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082TAtanMagnitude = N3.frac (1724169881) (500000000) := by simp only [q11EdgeS005G028082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1724169881 : Int) * 500000000 = (1724169881 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G028082T = q11EdgeS005G028082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G028082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082TAtanMagnitude = q11EdgeS005G028082TAtanReduced := by
  have hBridge1 : q11EdgeS005G028082TAtanMagnitude = N3.frac (1724169881) (500000000) := by simp only [q11EdgeS005G028082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G028082TAtanReduced = N3.frac (500000000) (1724169881) := by simp only [q11EdgeS005G028082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (1724169881 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G028082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (1724169881 : Int) = (500000000 : Int) * 1 * (1724169881 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G028082TAtanMagnitude) = N3.frac (500000000) (1724169881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G028082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G028082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G028082TAtanMagnitude) = N3.frac (500000000) (1724169881) := hBridge14.trans hBridge13
  have hInt16 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 1724169881 = (500000000 : Int) * 1724169881 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G028082TAtanMagnitude) = q11EdgeS005G028082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G028082TAtanIndex_exact : atIdx q11EdgeS005G028082TAtanReduced = q11EdgeS005G028082TAtanIndex := by
  have hBridge1 : q11EdgeS005G028082TAtanReduced = N3.frac (500000000) (1724169881) := by simp only [q11EdgeS005G028082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1724169881 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1724169881 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (1724169881 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (500000000 : Int) * 8 < (3 : Int) * 1724169881 := by decide +kernel
  have hBridge33 : q11EdgeS005G028082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G028082TAtanIndex]
theorem q11EdgeS005G028082TAtanRatio_exact : (q11EdgeS005G028082TAtanReduced - (q11EdgeS005G028082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082TAtanReduced * ((q11EdgeS005G028082TAtanIndex : Rat) / 4)) = q11EdgeS005G028082TAtanRatio := by
  have hBridge1 : q11EdgeS005G028082TAtanReduced = N3.frac (500000000) (1724169881) := by simp only [q11EdgeS005G028082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G028082TAtanRatio = N3.frac (275830119) (7396679524) := by simp only [q11EdgeS005G028082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G028082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G028082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (6896679524 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 4 - (1 : Int) * 1724169881) * (6896679524 : Int) = (275830119 : Int) * 1724169881 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G028082TAtanReduced - ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (275830119) (6896679524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (1 : Int) * (1724169881 : Int) = (125000000 : Int) * 1724169881 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082TAtanReduced * ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (125000000) (1724169881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1724169881 + (125000000 : Int) * 1) * (1724169881 : Int) = (1849169881 : Int) * 1 * 1724169881 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G028082TAtanReduced * ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1849169881) (1724169881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6896679524 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1724169881 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7396679524 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1849169881 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (275830119 : Int) * 1724169881 * (7396679524 : Int) = (275830119 : Int) * 6896679524 * (1849169881 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G028082TAtanReduced - ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082TAtanReduced * ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (275830119) (7396679524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (7396679524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7396679524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (275830119 : Int) * 7396679524 = (275830119 : Int) * 7396679524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082TAtanReduced - ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082TAtanReduced * ((q11EdgeS005G028082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082TAtanDown_exact : rdn q11EdgeS005G028082TAtanRatio = q11EdgeS005G028082TAtanDown := by
  have hBridge1 : q11EdgeS005G028082TAtanRatio = N3.frac (275830119) (7396679524) := by simp only [q11EdgeS005G028082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (7396679524 : Nat) := by decide +kernel
  have hInt3 : (41001968808 : Int) * 7396679524 ≤ (275830119 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (275830119 : Int) * 1099511627776 < ((41001968808 : Int)+1) * 7396679524 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G028082TAtanRatio * (1099511627776 : Rat)⌋ = (41001968808 : Int) := N3.floor_mul (41001968808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G028082TAtanRatio) = N3.frac (41001968808) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41001968808 : Int) * 137438953472 = (5125246101 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G028082TAtanRatio) = q11EdgeS005G028082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G028082TAtanUp_exact : rup q11EdgeS005G028082TAtanRatio = q11EdgeS005G028082TAtanUp := by
  have hBridge1 : q11EdgeS005G028082TAtanRatio = N3.frac (275830119) (7396679524) := by simp only [q11EdgeS005G028082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G028082TAtanRatio) = N3.frac (-275830119) (7396679524) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (275830119) (7396679524))
  have hInt3 : 0 < (7396679524 : Nat) := by decide +kernel
  have hInt4 : (-41001968809 : Int) * 7396679524 ≤ (-275830119 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-275830119 : Int) * 1099511627776 < ((-41001968809 : Int)+1) * 7396679524 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G028082TAtanRatio) * (1099511627776 : Rat)⌋ = (-41001968809 : Int) := N3.floor_mul (-41001968809 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G028082TAtanRatio) = N3.frac (41001968809) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082TAtanUp = N3.frac (41001968809) (1099511627776) := by simp only [q11EdgeS005G028082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (41001968809 : Int) * 1099511627776 = (41001968809 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G028082TAtanRatio) = q11EdgeS005G028082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G028082TAtanH0 : Rat := ((925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G028082TAtanH1 : Rat := ((48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G028082TAtanH2 : Rat := ((518464026920509947622503470646125953054311744362334050564757024534053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G028082TAtanH3 : Rat := ((3920690792995963781740229435447775581143616471 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G028082TAtanH4 : Rat := ((207547711917902048082815 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G028082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082TAtanP1 : Rat := ((26268147595815702201 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G028082TAtanP2 : Rat := ((690015578115558255644534083270716244401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G028082TAtanP3 : Rat := ((18125431049351583450884511455836161774633000884999349626601 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G028082TAtanP4 : Rat := ((476121498042148077135823606465094293025692065659888742259692123548581963848801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G028082TAtanP5 : Rat := ((12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G028082TAtanP6 : Rat := ((328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G028082TAtanH6_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 6 0 = q11EdgeS005G028082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G028082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G028082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G028082TAtanH5_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 5 1 = q11EdgeS005G028082TAtanH5 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-26268147595815702201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH6)) = q11EdgeS005G028082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 5 0 q11EdgeS005G028082TAtanH6 q11EdgeS005G028082TAtanH5
    q11EdgeS005G028082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0bd0e57248572a6d : q11EdgeS005G028082TAtanH4 = N3.frac (207547711917902048082815) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanH4_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 4 2 = q11EdgeS005G028082TAtanH4 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-26268147595815702201 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-26268147595815702201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH5) = N3.frac (-26268147595815702201) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-26268147595815702201 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207547711917902048082815 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH5)) = N3.frac (207547711917902048082815) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH4 = N3.frac (207547711917902048082815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0bd0e57248572a6d
  have hInt23 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (207547711917902048082815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207547711917902048082815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH5)) = q11EdgeS005G028082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 4 1 q11EdgeS005G028082TAtanH5 q11EdgeS005G028082TAtanH4
    q11EdgeS005G028082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_cca333d236d1e5a1 : q11EdgeS005G028082TAtanH3 = N3.frac (3920690792995963781740229435447775581143616471) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanH3_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 3 3 = q11EdgeS005G028082TAtanH3 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH4 = N3.frac (207547711917902048082815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0bd0e57248572a6d
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-26268147595815702201 : Int) * (207547711917902048082815 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-605765992203698738579568648333720558419535 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH4) = N3.frac (-605765992203698738579568648333720558419535) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-605765992203698738579568648333720558419535 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3920690792995963781740229435447775581143616471 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH4)) = N3.frac (3920690792995963781740229435447775581143616471) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH3 = N3.frac (3920690792995963781740229435447775581143616471) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cca333d236d1e5a1
  have hInt23 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (3920690792995963781740229435447775581143616471 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3920690792995963781740229435447775581143616471 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH4)) = q11EdgeS005G028082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 3 2 q11EdgeS005G028082TAtanH4 q11EdgeS005G028082TAtanH3
    q11EdgeS005G028082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_29169ffc1448021d : q11EdgeS005G028082TAtanH2 = N3.frac (518464026920509947622503470646125953054311744362334050564757024534053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanH2_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 2 4 = q11EdgeS005G028082TAtanH2 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH3 = N3.frac (3920690792995963781740229435447775581143616471) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cca333d236d1e5a1
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-26268147595815702201 : Int) * (3920690792995963781740229435447775581143616471 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-102989284427973684967313955800387482640657154314393939297494552671 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH3) = N3.frac (-102989284427973684967313955800387482640657154314393939297494552671) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-102989284427973684967313955800387482640657154314393939297494552671 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518464026920509947622503470646125953054311744362334050564757024534053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH3)) = N3.frac (518464026920509947622503470646125953054311744362334050564757024534053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH2 = N3.frac (518464026920509947622503470646125953054311744362334050564757024534053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_29169ffc1448021d
  have hInt23 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (518464026920509947622503470646125953054311744362334050564757024534053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518464026920509947622503470646125953054311744362334050564757024534053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH3)) = q11EdgeS005G028082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 2 3 q11EdgeS005G028082TAtanH3 q11EdgeS005G028082TAtanH2
    q11EdgeS005G028082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fa1caece9c128f69 : q11EdgeS005G028082TAtanH1 = N3.frac (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanH1_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 1 5 = q11EdgeS005G028082TAtanH1 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH2 = N3.frac (518464026920509947622503470646125953054311744362334050564757024534053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_29169ffc1448021d
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-26268147595815702201 : Int) * (518464026920509947622503470646125953054311744362334050564757024534053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-13619089582268920884712023726650257347926885784081324761345735852316457905495173031550653 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH2) = N3.frac (-13619089582268920884712023726650257347926885784081324761345735852316457905495173031550653) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-13619089582268920884712023726650257347926885784081324761345735852316457905495173031550653 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH2)) = N3.frac (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH1 = N3.frac (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fa1caece9c128f69
  have hInt23 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH2)) = q11EdgeS005G028082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 1 4 q11EdgeS005G028082TAtanH2 q11EdgeS005G028082TAtanH1
    q11EdgeS005G028082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0d37be197e5314fb : q11EdgeS005G028082TAtanH0 = N3.frac (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanH0_exact : hsum (-q11EdgeS005G028082TAtanDown ^ 2) 0 6 = q11EdgeS005G028082TAtanH0 := by
  have hBridge1 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (-26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082TAtanH1 = N3.frac (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fa1caece9c128f69
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-26268147595815702201 : Int) * (48975320911801764688180338306170711228257177565234347056648092355032850651838803973443347401 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-428830319421216003091006101645119107483750445310774454127165131310699927537515076875563835666224311539601109867 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH1) = N3.frac (-428830319421216003091006101645119107483750445310774454127165131310699927537515076875563835666224311539601109867) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-428830319421216003091006101645119107483750445310774454127165131310699927537515076875563835666224311539601109867 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH1)) = N3.frac (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082TAtanH0 = N3.frac (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0d37be197e5314fb
  have hInt23 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G028082TAtanDown ^ 2)) * q11EdgeS005G028082TAtanH1)) = q11EdgeS005G028082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G028082TAtanDown ^ 2) 0 5 q11EdgeS005G028082TAtanH1 q11EdgeS005G028082TAtanH0
    q11EdgeS005G028082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G028082TAtanP0_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G028082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_9aec68a1df124174 : q11EdgeS005G028082TAtanP1 = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP1_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082TAtanP1 := by
  have hBridge1 : q11EdgeS005G028082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP0 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP1 = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9aec68a1df124174
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26268147595815702201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (26268147595815702201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP0 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 0 q11EdgeS005G028082TAtanP0 q11EdgeS005G028082TAtanP1 q11EdgeS005G028082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_214958eff182c47f : q11EdgeS005G028082TAtanP2 = N3.frac (690015578115558255644534083270716244401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP2_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082TAtanP2 := by
  have hBridge1 : q11EdgeS005G028082TAtanP1 = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9aec68a1df124174
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (26268147595815702201 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (690015578115558255644534083270716244401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP1 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (690015578115558255644534083270716244401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP2 = N3.frac (690015578115558255644534083270716244401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_214958eff182c47f
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (690015578115558255644534083270716244401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (690015578115558255644534083270716244401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP1 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 1 q11EdgeS005G028082TAtanP1 q11EdgeS005G028082TAtanP2 q11EdgeS005G028082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_a46e93366b680573 : q11EdgeS005G028082TAtanP3 = N3.frac (18125431049351583450884511455836161774633000884999349626601) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP3_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082TAtanP3 := by
  have hBridge1 : q11EdgeS005G028082TAtanP2 = N3.frac (690015578115558255644534083270716244401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_214958eff182c47f
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (690015578115558255644534083270716244401 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (18125431049351583450884511455836161774633000884999349626601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP2 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (18125431049351583450884511455836161774633000884999349626601) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP3 = N3.frac (18125431049351583450884511455836161774633000884999349626601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a46e93366b680573
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18125431049351583450884511455836161774633000884999349626601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (18125431049351583450884511455836161774633000884999349626601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP2 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 2 q11EdgeS005G028082TAtanP2 q11EdgeS005G028082TAtanP3 q11EdgeS005G028082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_01ba72f6c8b1ad1d : q11EdgeS005G028082TAtanP4 = N3.frac (476121498042148077135823606465094293025692065659888742259692123548581963848801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP4_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082TAtanP4 := by
  have hBridge1 : q11EdgeS005G028082TAtanP3 = N3.frac (18125431049351583450884511455836161774633000884999349626601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a46e93366b680573
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (18125431049351583450884511455836161774633000884999349626601 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (476121498042148077135823606465094293025692065659888742259692123548581963848801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP3 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (476121498042148077135823606465094293025692065659888742259692123548581963848801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP4 = N3.frac (476121498042148077135823606465094293025692065659888742259692123548581963848801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_01ba72f6c8b1ad1d
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476121498042148077135823606465094293025692065659888742259692123548581963848801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (476121498042148077135823606465094293025692065659888742259692123548581963848801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP3 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 3 q11EdgeS005G028082TAtanP3 q11EdgeS005G028082TAtanP4 q11EdgeS005G028082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e852aec48ac9fc5 : q11EdgeS005G028082TAtanP5 = N3.frac (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP5_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082TAtanP5 := by
  have hBridge1 : q11EdgeS005G028082TAtanP4 = N3.frac (476121498042148077135823606465094293025692065659888742259692123548581963848801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_01ba72f6c8b1ad1d
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (476121498042148077135823606465094293025692065659888742259692123548581963848801 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP4 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP5 = N3.frac (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e852aec48ac9fc5
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP4 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 4 q11EdgeS005G028082TAtanP4 q11EdgeS005G028082TAtanP5 q11EdgeS005G028082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_2731604bd057bef9 : q11EdgeS005G028082TAtanP6 = N3.frac (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanP6_exact : (q11EdgeS005G028082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082TAtanP6 := by
  have hBridge1 : q11EdgeS005G028082TAtanP5 = N3.frac (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e852aec48ac9fc5
  have hBridge2 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (5125246101 : Int) * (5125246101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26268147595815702201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G028082TAtanDown ^ 2) = (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanDown) := pow_two q11EdgeS005G028082TAtanDown
  have hBridge9 : (q11EdgeS005G028082TAtanDown ^ 2) = N3.frac (26268147595815702201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (12506829784112022574945656733797902196532393552267984520463514285109478758096201170123964406911001 : Int) * (26268147595815702201 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G028082TAtanP5 * (q11EdgeS005G028082TAtanDown ^ 2)) = N3.frac (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G028082TAtanP6 = N3.frac (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2731604bd057bef9
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082TAtanP5 * (q11EdgeS005G028082TAtanDown ^ 2)) = q11EdgeS005G028082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082TAtanDown ^ 2) 5 q11EdgeS005G028082TAtanP5 q11EdgeS005G028082TAtanP6 q11EdgeS005G028082TAtanP5_exact hBridge19
def q11EdgeS005G028082TAtanSeries : QI := ⟨((1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331 : Rat) / (5005 * 2 ^ 481)), ((1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G028082TAtanShifted : QI := ⟨((841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747 : Rat) / (477313995361328125 * 2 ^ 481)), ((841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G028082TAtanPositive : QI := ⟨((3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Rat) / (477313995361328125 * 2 ^ 481)), ((3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G028082TAtanValue : QI := ⟨((1416768958971 : Rat) / 1099511627776), ((1416768958973 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_15a8d25ebc7b9d83 : q11EdgeS005G028082TAtanSeries.lo = N3.frac (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_2fd526c17ac9e335 : q11EdgeS005G028082TAtanSeries.hi = N3.frac (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G028082TAtanSeries_exact : atser q11EdgeS005G028082TAtanRatio = q11EdgeS005G028082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G028082TAtanRatio q11EdgeS005G028082TAtanDown q11EdgeS005G028082TAtanUp q11EdgeS005G028082TAtanH0 q11EdgeS005G028082TAtanP6 q11EdgeS005G028082TAtanSeries
    q11EdgeS005G028082TAtanDown_exact q11EdgeS005G028082TAtanUp_exact q11EdgeS005G028082TAtanH0_exact q11EdgeS005G028082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G028082TAtanSeries.lo = N3.frac (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15a8d25ebc7b9d83
      have hBridge3 : q11EdgeS005G028082TAtanSeries.hi = N3.frac (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fd526c17ac9e335
      have hBridge4 : q11EdgeS005G028082TAtanDown = N3.frac (5125246101) (137438953472) := by simp only [q11EdgeS005G028082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G028082TAtanUp = N3.frac (41001968809) (1099511627776) := by simp only [q11EdgeS005G028082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G028082TAtanH0 = N3.frac (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0d37be197e5314fb
      have hBridge7 : q11EdgeS005G028082TAtanP6 = N3.frac (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2731604bd057bef9
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 137438953472 ≤ (5125246101 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (5125246101 : Int) * (925460597513334795760057824376583110565105337636305251373515227485547386133645717674253129287544989171770443828373 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (4743213319034349457476867695920625343126258038374762045647933814334429774632209179425312638968038863614703686498408231423673 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) = N3.frac (4743213319034349457476867695920625343126258038374762045647933814334429774632209179425312638968038863614703686498408231423673) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (5125246101 : Int) * (328531250724798443595076991832553779453037030940495972365094094568822716893747056894569819351473705506755558126813201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) = N3.frac (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((4743213319034349457476867695920625343126258038374762045647933814334429774632209179425312638968038863614703686498408231423673 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) - ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((4743213319034349457476867695920625343126258038374762045647933814334429774632209179425312638968038863614703686498408231423673 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1683803511833926647046536775184605103014491955436393345370402256686983905919903934629119134703414957752521153449528221980579301 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1164757963143252257393515548961610718426166332727086734510989747747585868350396648771348764993698710822320493969911128908515990189319284939230752101 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) + ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1164757963143252257393515548961610718426166332727086734510989747747585868350396648771348764993698710822320493969911128908515990189319284939230752101) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((41001968809 : Int) * 137438953472 - (5125246101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have hBridge46 : (q11EdgeS005G028082TAtanUp - q11EdgeS005G028082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((1164757963143252257393515548961610718426166332727086734510989747747585868350396648771348764993698710822320493969911128908515990189319284939230752101 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) + ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G028082TAtanUp - q11EdgeS005G028082TAtanDown)) = N3.frac (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) - ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G028082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanH0) + ((q11EdgeS005G028082TAtanDown * q11EdgeS005G028082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G028082TAtanUp - q11EdgeS005G028082TAtanDown)) = q11EdgeS005G028082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_f589c05ae5a657ca : q11EdgeS005G028082TAtanShifted.lo = N3.frac (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_3a0351e6afa94b5c : q11EdgeS005G028082TAtanShifted.hi = N3.frac (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G028082TAtanShifted_exact : atanS q11EdgeS005G028082TAtanReduced = q11EdgeS005G028082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G028082TAtanReduced q11EdgeS005G028082TAtanRatio q11EdgeS005G028082TAtanIndex q11EdgeS005G028082TAtanSeries q11EdgeS005G028082TAtanShifted
    q11EdgeS005G028082TAtanIndex_exact q11EdgeS005G028082TAtanRatio_exact q11EdgeS005G028082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G028082TAtanShifted.lo = N3.frac (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f589c05ae5a657ca
      have hBridge3 : q11EdgeS005G028082TAtanShifted.hi = N3.frac (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a0351e6afa94b5c
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (244978663126864154172 : Rat) = N3.frac (244978663126864154172) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154172 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (244978663126864154172 : Int) * 1 * (250000000000000000000 : Int) = (61244665781716038543 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((244978663126864154172 : Rat) / ((10 : Rat)^21)) = N3.frac (61244665781716038543) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (244978663126864154174 : Rat) = N3.frac (244978663126864154174) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154174 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (244978663126864154174 : Int) * 1 * (500000000000000000000 : Int) = (122489331563432077087 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((244978663126864154174 : Rat) / ((10 : Rat)^21)) = N3.frac (122489331563432077087) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G028082TAtanSeries.lo = N3.frac (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15a8d25ebc7b9d83
      have hBridge23 : q11EdgeS005G028082TAtanSeries.hi = N3.frac (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fd526c17ac9e335
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((61244665781716038543 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1164757963143252256096986844849487200200333015834940805189830942061562992415186911122371157435372681157898760248281611439074702033182554014184690331 : Int) * 250000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747 : Int) * 250000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G028082TAtanSeries.lo) = N3.frac (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((122489331563432077087 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1164757963171672787198980490267855762633037135027399039278489957839061324966795864685470300980007978078745389638908132194761007537423509010724629861 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949 : Int) * 500000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G028082TAtanSeries.hi) = N3.frac (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G028082TAtanSeries.lo) = q11EdgeS005G028082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G028082TAtanSeries.hi) = q11EdgeS005G028082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G028082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_620a8de100db7aac : q11EdgeS005G028082TAtanPositive.lo = N3.frac (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4152185d2a9b29db : q11EdgeS005G028082TAtanPositive.hi = N3.frac (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082TAtanPositive_exact : atanP q11EdgeS005G028082TAtanMagnitude = q11EdgeS005G028082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082TAtanMagnitude q11EdgeS005G028082TAtanReduced q11EdgeS005G028082TAtanShifted q11EdgeS005G028082TAtanPositive q11EdgeS005G028082TAtanReduced_exact q11EdgeS005G028082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G028082TAtanMagnitude = N3.frac (1724169881) (500000000) := by simp only [q11EdgeS005G028082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082TAtanShifted.lo = N3.frac (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f589c05ae5a657ca
  have hBridge3 : q11EdgeS005G028082TAtanShifted.hi = N3.frac (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a0351e6afa94b5c
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (1724169881 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (841142983034400854545249381459063979386522149376543455811540587322731981169556473968338829518729416463905876103854265681488760550356315085924795286670863803620949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082TAtanShifted.hi) = N3.frac (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (841142983031690461482229528687715529020982246142737091415469539483219055545490190180153797078943744787684490379409148682977823749848625077102658598142864739000747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082TAtanShifted.lo) = N3.frac (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082TAtanPositive.lo = N3.frac (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_620a8de100db7aac
  have hBridge46 : q11EdgeS005G028082TAtanPositive.hi = N3.frac (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4152185d2a9b29db
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082TAtanShifted.hi) = q11EdgeS005G028082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082TAtanShifted.lo) = q11EdgeS005G028082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082TAtanValue_exact : atanI q11LiteralS005G028082T = q11EdgeS005G028082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G028082T q11EdgeS005G028082TAtanMagnitude q11EdgeS005G028082TAtanPositive q11EdgeS005G028082TAtanValue q11EdgeS005G028082TAtanMagnitude_exact q11EdgeS005G028082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G028082T = N3.frac (1724169881) (500000000) := by simp only [q11LiteralS005G028082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082TAtanPositive.lo = N3.frac (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_620a8de100db7aac
  have hBridge3 : q11EdgeS005G028082TAtanPositive.hi = N3.frac (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4152185d2a9b29db
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (1724169881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G028082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (1416768958971 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2205831000638318174133463652641559069915889049524991387228543020022524357774796373230150093071883626865725514299457668926866403308413804676793126325380391481901056 rfl
  have hInt11 : (3840000574675929878692896156970728407526766904269558476992929555314798089380665415337436482112042646358899600972361696165135526961878743679726609844745770830127531 : Int) * 1099511627776 < ((1416768958971 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 774277545491202455380256694784816769369338478863638642459353819677218064861793998607872529195415513235694657488307862153707082690662631930182873674619608518098943 rfl
  have hBridge12 : (rdn q11EdgeS005G028082TAtanPositive.lo) = N3.frac (1416768958971) 1099511627776 := root129_rdn_cert (1416768958971 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1416768958973 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2205831159525854407969132760541118884936757307493343786955010315595795560525840266945632187279025549682475234459407481569602697516109047947764075450053384300658687 rfl
  have hInt15 : (3840000574678640271770816552472724461039875409240496720585426740796254165153171183324120226665011269894311099808143308864153564621325261343951613963269152077782613 : Int) * 1099511627776 ≤ (1416768958973 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 774277386603666221544587586885256954348470220895286242732886524103946862110750104892390434988273590418944937328358049510970788482967388659211924549946615699341312 rfl
  have hBridge16 : (rup q11EdgeS005G028082TAtanPositive.hi) = N3.frac (1416768958973) 1099511627776 := root129_rup_cert (1416768958973 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G028082TAtanValue.lo = N3.frac (1416768958971) (1099511627776) := by simp only [q11EdgeS005G028082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G028082TAtanValue.hi = N3.frac (1416768958973) (1099511627776) := by simp only [q11EdgeS005G028082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1416768958971 : Int) * 1099511627776 = (1416768958971 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G028082TAtanPositive.lo) = q11EdgeS005G028082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1416768958973 : Int) * 1099511627776 = (1416768958973 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G028082TAtanPositive.hi) = q11EdgeS005G028082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G028082T : QI := ⟨((1416768958971 : Rat) / 549755813888), ((1416768958973 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082T_exact : smul 2 (atanI q11LiteralS005G028082T) = q11EdgeS005G028082T := by
  exact q11TFromAtan082_exact q11LiteralS005G028082T q11EdgeS005G028082TAtanValue q11EdgeS005G028082T q11EdgeS005G028082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G028082TAtanValue.lo = N3.frac (1416768958971) (1099511627776) := by simp only [q11EdgeS005G028082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G028082TAtanValue.hi = N3.frac (1416768958973) (1099511627776) := by simp only [q11EdgeS005G028082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G028082T.lo = N3.frac (1416768958971) (549755813888) := by simp only [q11EdgeS005G028082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G028082T.hi = N3.frac (1416768958973) (549755813888) := by simp only [q11EdgeS005G028082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1416768958971 : Int) * (549755813888 : Int) = (1416768958971 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G028082TAtanValue.lo) = N3.frac (1416768958971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1416768958971 : Int) * 549755813888 = (1416768958971 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G028082TAtanValue.lo) = q11EdgeS005G028082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1416768958973 : Int) * (549755813888 : Int) = (1416768958973 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G028082TAtanValue.hi) = N3.frac (1416768958973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1416768958973 : Int) * 549755813888 = (1416768958973 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G028082TAtanValue.hi) = q11EdgeS005G028082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
