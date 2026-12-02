/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.Edges08_08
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

def q11EdgeS005G033082PE : List EV := [q11EdgeS005G033082P00, q11EdgeS005G033082P01, q11EdgeS005G033082P02, q11EdgeS005G033082P03, q11EdgeS005G033082P04, q11EdgeS005G033082P05, q11EdgeS005G033082P06, q11EdgeS005G033082P07, q11EdgeS005G033082P08]
def q11EdgeS005G033082FE : List EV := [q11EdgeS005G033082F00, q11EdgeS005G033082F01, q11EdgeS005G033082F02, q11EdgeS005G033082F03, q11EdgeS005G033082F04]
theorem q11EdgeS005G033082PE_exact : q11PEdges q11EdgeS005G033082X q11EdgeS005G033082Y = q11EdgeS005G033082PE := by
  change [edge (q11EdgeS005G033082X - pinnedEdge 0) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 1) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 2) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 3) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 4) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 5) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 6) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 7) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X - pinnedEdge 8) q11EdgeS005G033082Y] = q11EdgeS005G033082PE
  rw [q11EdgeS005G033082P00_exact, q11EdgeS005G033082P01_exact, q11EdgeS005G033082P02_exact, q11EdgeS005G033082P03_exact, q11EdgeS005G033082P04_exact, q11EdgeS005G033082P05_exact, q11EdgeS005G033082P06_exact, q11EdgeS005G033082P07_exact, q11EdgeS005G033082P08_exact]
  rfl
theorem q11EdgeS005G033082FE_exact : q11FEdges q11EdgeS005G033082X q11EdgeS005G033082Y = q11EdgeS005G033082FE := by
  change [edge (q11EdgeS005G033082X + frequencyEdge 0) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X + frequencyEdge 1) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X + frequencyEdge 2) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X + frequencyEdge 3) q11EdgeS005G033082Y, edge (q11EdgeS005G033082X + frequencyEdge 4) q11EdgeS005G033082Y] = q11EdgeS005G033082FE
  rw [q11EdgeS005G033082F00_exact, q11EdgeS005G033082F01_exact, q11EdgeS005G033082F02_exact, q11EdgeS005G033082F03_exact, q11EdgeS005G033082F04_exact]
  rfl
def q11EdgeS005G033082W : QI := ⟨((-99855832514349683678164454303601865212696616030097827 : Rat) / 79777822301607410277254430720000000000000000000000000), ((-99855832485334110511063948344728440299126024886743683 : Rat) / 79777822301607410277254430720000000000000000000000000)⟩
def q11EdgeS005G033082D : QI := ⟨((60841285979822958601300256217004931210722839107 : Rat) / 27230830012281996041302845685760000000000000000), ((60841286039420395149003404567146369627763112003 : Rat) / 27230830012281996041302845685760000000000000000)⟩
theorem q11EdgeS005G033082WCore_exact : q11WIcore q11EdgeS005G033082X q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 = q11EdgeS005G033082W := by
  exact q11WICore082_exact q11EdgeS005G033082X q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G033082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G033082X = (Li2Lean.P0.Q11Data.N3.frac (-16976180818253340879191) (198130364968397742205000)) := by unfold q11EdgeS005G033082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G033082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (167172029919) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (334344059841) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G033082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (105006050571) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (420024202691) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G033082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (120651252515) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (241302505031) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G033082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (261940934589) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (261940934591) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G033082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (136472235779) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (272944471559) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G033082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (275261540913) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (137630770457) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G033082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (67430944411) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (539447555301) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G033082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (514091779571) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (514091779575) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G033082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (237839598773) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (475679197549) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G033082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-97752755601) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-195505511201) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G033082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27831338999) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-445301423981) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G033082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (276264102797) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (276264102877) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G033082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (90964548849) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (1455432781763) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G033082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (739387922217) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1478775844437) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G033082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1493560021) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (47793920673) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G033082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21004928193) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (21004928197) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G033082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21526309133) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-86105236513) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G033082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((167172029919 : Int) * (1099511627776) - (475679197549) * (549755813888)) * (1099511627776) = (-141335137711) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (167172029919) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (475679197549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-141335137711) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((334344059841 : Int) * (549755813888) - (237839598773) * (1099511627776)) * (1099511627776) = (-141335137705) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (334344059841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (237839598773) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-141335137705) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-141335137711) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-141335137705) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((1493560021 : Int) * (1099511627776) - (21004928197) * (17179869184)) * (1099511627776) = (74582913147) * (17179869184) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (1493560021) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (21004928197) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (74582913147) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((47793920673 : Int) * (1099511627776) - (21004928193) * (549755813888)) * (1099511627776) = (74582913153) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (47793920673) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (21004928193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (74582913153) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (74582913147) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (74582913153) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-141335137711 : Int) * (1099511627776) + (74582913147) * (1099511627776)) * (274877906944) = (-16688056141) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-141335137711) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (74582913147) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-16688056141) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-141335137705 : Int) * (1099511627776) + (74582913153) * (1099511627776)) * (137438953472) = (-8344028069) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-141335137705) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (74582913153) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8344028069) (137438953472)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16688056141) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-8344028069) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-16976180818253340879191 : Int) * (157148464642155793327314923)) * (12984671598568914433146880000000000000000000000000) = (-2667780751076128543046695517160883067828154467293) * (198130364968397742205000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-16976180818253340879191) (198130364968397742205000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2667780751076128543046695517160883067828154467293) (12984671598568914433146880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-16976180818253340879191 : Int) * (1257187716482548928405104471)) * (103877372788551315465175040000000000000000000000000) = (-21342245997494766591539004441407061358095344962961) * (198130364968397742205000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-16976180818253340879191) (198130364968397742205000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-21342245997494766591539004441407061358095344962961) (103877372788551315465175040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (198130364968397742205000) := by decide +kernel
      have hN3W0077 : (-16976180818253340879191 : Int) * 1 < (0 : Int) * (198130364968397742205000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-16976180818253340879191) (198130364968397742205000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2667780751076128543046695517160883067828154467293) (12984671598568914433146880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-21342245997494766591539004441407061358095344962961) (103877372788551315465175040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-97752755601 : Int) * (549755813888) - (47793920673) * (274877906944)) * (549755813888) = (-243299431875) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-97752755601) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (47793920673) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-243299431875) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-195505511201 : Int) * (17179869184) - (1493560021) * (549755813888)) * (549755813888) = (-243299431873) * (549755813888) * (17179869184) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-195505511201) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1493560021) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (-243299431873) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-243299431875) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-243299431873) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-2667780751076128543046695517160883067828154467293 : Int) * (549755813888) + (-243299431875) * (12984671598568914433146880000000000000000000000000)) * (12984671598568914433146880000000000000000000000000) = (-8414265177812670888035185834550252078753447436043) * (12984671598568914433146880000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-2667780751076128543046695517160883067828154467293) (12984671598568914433146880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-243299431875) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-8414265177812670888035185834550252078753447436043) (12984671598568914433146880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-21342245997494766591539004441407061358095344962961 : Int) * (549755813888) + (-243299431873) * (103877372788551315465175040000000000000000000000000)) * (103877372788551315465175040000000000000000000000000) = (-67314121411009201670705811902158594866396126212961) * (103877372788551315465175040000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-21342245997494766591539004441407061358095344962961) (103877372788551315465175040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-243299431873) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-67314121411009201670705811902158594866396126212961) (103877372788551315465175040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8414265177812670888035185834550252078753447436043) (12984671598568914433146880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-67314121411009201670705811902158594866396126212961) (103877372788551315465175040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-8414265177812670888035185834550252078753447436043 : Int) * (2000000000000000000000) + (1693147180559945309417) * (12984671598568914433146880000000000000000000000000)) * (12984671598568914433146880000000000000000000000000) = (2578214875994206844006184767682061362550637043957) * (12984671598568914433146880000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-8414265177812670888035185834550252078753447436043) (12984671598568914433146880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2578214875994206844006184767682061362550637043957) (12984671598568914433146880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-67314121411009201670705811902158594866396126212961 : Int) * (1000000000000000000000) + (846573590279972654709) * (103877372788551315465175040000000000000000000000000)) * (103877372788551315465175040000000000000000000000000) = (20625719019445820185677091602094188321769137147039) * (103877372788551315465175040000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-67314121411009201670705811902158594866396126212961) (103877372788551315465175040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20625719019445820185677091602094188321769137147039) (103877372788551315465175040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2578214875994206844006184767682061362550637043957) (12984671598568914433146880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20625719019445820185677091602094188321769137147039) (103877372788551315465175040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((167172029919 : Int) * (1099511627776) - (420024202691) * (549755813888)) * (1099511627776) = (-85680142853) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (167172029919) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (420024202691) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-85680142853) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((334344059841 : Int) * (274877906944) - (105006050571) * (1099511627776)) * (1099511627776) = (-85680142443) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (334344059841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (105006050571) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-85680142443) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-85680142853) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-85680142443) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-85680142853)) * (103079215104000000000000) = (-599760999971) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-85680142853) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-85680142443)) * (34359738368000000000000) = (-199920332367) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-85680142443) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((105006050571 : Int) * (549755813888) - (241302505031) * (274877906944)) * (549755813888) = (-31290403889) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (105006050571) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (241302505031) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-31290403889) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((420024202691 : Int) * (274877906944) - (120651252515) * (1099511627776)) * (1099511627776) = (-62580807369) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (420024202691) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (120651252515) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-62580807369) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31290403889) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-62580807369) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-31290403889)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-31290403889) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-62580807369)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-62580807369) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((120651252515 : Int) * (549755813888) - (261940934591) * (274877906944)) * (549755813888) = (-20638429561) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (120651252515) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (261940934591) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-20638429561) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((241302505031 : Int) * (549755813888) - (261940934589) * (549755813888)) * (274877906944) = (-10319214779) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (241302505031) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (261940934589) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-10319214779) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-20638429561) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-10319214779) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-20638429561)) * (8246337208320000000000) = (-88912547443844144933) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-20638429561) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-88912547443844144933) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-10319214779)) * (4123168604160000000000) = (-44456273715459913087) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-10319214779) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-44456273715459913087) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-88912547443844144933) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-44456273715459913087) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((261940934589 : Int) * (549755813888) - (272944471559) * (549755813888)) * (274877906944) = (-5501768485) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (261940934589) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (272944471559) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5501768485) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((261940934591 : Int) * (274877906944) - (136472235779) * (549755813888)) * (549755813888) = (-11003536967) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (261940934591) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (136472235779) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-11003536967) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5501768485) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-11003536967) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-5501768485)) * (20615843020800000000000) = (-227706241732965503713) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5501768485) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-227706241732965503713) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-11003536967)) * (206158430208000000000000) = (-2277062416708837633543) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-11003536967) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2277062416708837633543) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-227706241732965503713) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2277062416708837633543) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((136472235779 : Int) * (274877906944) - (137630770457) * (274877906944)) * (137438953472) = (-579267339) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (136472235779) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (137630770457) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-579267339) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((272944471559 : Int) * (549755813888) - (275261540913) * (549755813888)) * (274877906944) = (-1158534677) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (272944471559) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (275261540913) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1158534677) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-579267339) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-1158534677) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-579267339)) * (343597383680000000000) = (-1007362090532966581) * (7500000000) * (137438953472) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-579267339) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-1007362090532966581) (343597383680000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-1158534677)) * (2061584302080000000000) = (-6044172537980715649) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1158534677) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-6044172537980715649) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1007362090532966581) (343597383680000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6044172537980715649) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((275261540913 : Int) * (1099511627776) - (539447555301) * (549755813888)) * (1099511627776) = (11075526525) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (275261540913) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (539447555301) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11075526525) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((137630770457 : Int) * (137438953472) - (67430944411) * (274877906944)) * (274877906944) = (2768881635) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (137630770457) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (67430944411) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (2768881635) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11075526525) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2768881635) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11075526525)) * (1374389534720000000000) = (11875135464087314797) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11075526525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11875135464087314797) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2768881635)) * (1717986918400000000000) = (14843919350212818879) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2768881635) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (14843919350212818879) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11875135464087314797) (1374389534720000000000)), (Li2Lean.P0.Q11Data.N3.frac (14843919350212818879) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((67430944411 : Int) * (1099511627776) - (514091779575) * (137438953472)) * (1099511627776) = (25355775713) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (67430944411) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (514091779575) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25355775713) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((539447555301 : Int) * (1099511627776) - (514091779571) * (1099511627776)) * (549755813888) = (12677887865) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (539447555301) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (514091779571) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12677887865) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25355775713) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12677887865) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (25355775713)) * (103079215104000000000000) = (2377103973068394224287) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25355775713) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2377103973068394224287) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (12677887865)) * (10307921510400000000000) = (237710397466214422427) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12677887865) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (237710397466214422427) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2377103973068394224287) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (237710397466214422427) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((514091779571 : Int) * (1099511627776) - (475679197549) * (1099511627776)) * (549755813888) = (19206291011) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (514091779571) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (475679197549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19206291011) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((514091779575 : Int) * (549755813888) - (237839598773) * (1099511627776)) * (1099511627776) = (38412582029) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (514091779575) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (237839598773) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (38412582029) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19206291011) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (38412582029) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (19206291011)) * (51539607552000000000000) = (1800589782262043708989) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19206291011) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1800589782262043708989) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (38412582029)) * (103079215104000000000000) = (3601179565180337417971) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (38412582029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3601179565180337417971) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1800589782262043708989) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3601179565180337417971) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-27831338999 : Int) * (549755813888) - (-195505511201) * (68719476736)) * (549755813888) = (-27145200791) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-27831338999) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-195505511201) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-27145200791) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-445301423981 : Int) * (274877906944) - (-97752755601) * (1099511627776)) * (1099511627776) = (-54290401577) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-445301423981) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-97752755601) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-54290401577) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27145200791) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-54290401577) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-27145200791)) * (103079215104000000000000) = (-3960732924013983565681) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-27145200791) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-54290401577)) * (206158430208000000000000) = (-7921465847298421427407) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-54290401577) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((276264102797 : Int) * (1099511627776) - (-445301423981) * (1099511627776)) * (549755813888) = (360782763389) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (276264102797) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-445301423981) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (360782763389) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((276264102877 : Int) * (68719476736) - (-27831338999) * (1099511627776)) * (1099511627776) = (721565526861) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (276264102877) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-27831338999) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (721565526861) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (360782763389) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (721565526861) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (360782763389)) * (164926744166400000000000) = (23525874660577166792009) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (360782763389) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23525874660577166792009) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (721565526861)) * (109951162777600000000000) = (15683916442188862197747) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (721565526861) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15683916442188862197747) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23525874660577166792009) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (15683916442188862197747) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((90964548849 : Int) * (1099511627776) - (276264102877) * (68719476736)) * (1099511627776) = (1179168678707) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (90964548849) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (276264102877) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1179168678707) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1455432781763 : Int) * (1099511627776) - (276264102797) * (1099511627776)) * (549755813888) = (589584339483) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1455432781763) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (276264102797) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (589584339483) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1179168678707) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (589584339483) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1179168678707)) * (549755813888000000000000) = (2628577571393064604423) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1179168678707) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2628577571393064604423) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (589584339483)) * (274877906944000000000000) = (1314288785985210929487) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (589584339483) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1314288785985210929487) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2628577571393064604423) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1314288785985210929487) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((739387922217 : Int) * (1099511627776) - (1455432781763) * (274877906944)) * (1099511627776) = (1502118907105) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (739387922217) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1455432781763) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1502118907105) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((1478775844437 : Int) * (68719476736) - (90964548849) * (549755813888)) * (549755813888) = (751059453645) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (1478775844437) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (90964548849) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (751059453645) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1502118907105) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (751059453645) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1502118907105)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1502118907105) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (751059453645)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (751059453645) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-16688056141 : Int) * (103877372788551315465175040000000000000000000000000) - (20625719019445820185677091602094188321769137147039) * (274877906944)) * (103877372788551315465175040000000000000000000000000) = (-26932196859544089100347435250823512662589449647039) * (274877906944) * (103877372788551315465175040000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-16688056141) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (20625719019445820185677091602094188321769137147039) (103877372788551315465175040000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-26932196859544089100347435250823512662589449647039) (103877372788551315465175040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-8344028069 : Int) * (12984671598568914433146880000000000000000000000000) - (2578214875994206844006184767682061362550637043957) * (137438953472)) * (12984671598568914433146880000000000000000000000000) = (-3366524605864776578062059569386944937990090168957) * (137438953472) * (12984671598568914433146880000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-8344028069) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2578214875994206844006184767682061362550637043957) (12984671598568914433146880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3366524605864776578062059569386944937990090168957) (12984671598568914433146880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-26932196859544089100347435250823512662589449647039) (103877372788551315465175040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3366524605864776578062059569386944937990090168957) (12984671598568914433146880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-599760999971) * (1)) * (103079215104000000000000) = (-599760999971) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (-199920332367) * (1)) * (34359738368000000000000) = (-199920332367) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-599760999971 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-599760999971) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-199920332367 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (-199920332367) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-599760999971 : Int) * (8246337208320000000000) + (-88912547443844144933) * (103079215104000000000000)) * (68719476736000000000000) = (-740937895765208541089) * (103079215104000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-599760999971) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-88912547443844144933) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-740937895765208541089) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-199920332367 : Int) * (4123168604160000000000) + (-44456273715459913087) * (34359738368000000000000)) * (25769803776000000000000) = (-277851710871564706069) * (34359738368000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-199920332367) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-44456273715459913087) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-277851710871564706069) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-740937895765208541089) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-277851710871564706069) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-740937895765208541089 : Int) * (20615843020800000000000) + (-227706241732965503713) * (68719476736000000000000)) * (206158430208000000000000) = (-4499876104625280660397) * (68719476736000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-740937895765208541089) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-227706241732965503713) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4499876104625280660397) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-277851710871564706069 : Int) * (206158430208000000000000) + (-2277062416708837633543) * (25769803776000000000000)) * (13743895347200000000000) = (-299991740245423685473) * (25769803776000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-277851710871564706069) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2277062416708837633543) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-299991740245423685473) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4499876104625280660397) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-299991740245423685473) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-4499876104625280660397 : Int) * (343597383680000000000) + (-1007362090532966581) * (206158430208000000000000)) * (206158430208000000000000) = (-5104293358945060608997) * (206158430208000000000000) * (343597383680000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-4499876104625280660397) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1007362090532966581) (343597383680000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5104293358945060608997) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-299991740245423685473 : Int) * (2061584302080000000000) + (-6044172537980715649) * (13743895347200000000000)) * (41231686041600000000000) = (-1020858671495885369399) * (13743895347200000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-299991740245423685473) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-6044172537980715649) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1020858671495885369399) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5104293358945060608997) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1020858671495885369399) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-5104293358945060608997 : Int) * (1374389534720000000000) + (11875135464087314797) * (206158430208000000000000)) * (206158430208000000000000) = (-3323023039331963389447) * (206158430208000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-5104293358945060608997) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (11875135464087314797) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3323023039331963389447) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-1020858671495885369399 : Int) * (1717986918400000000000) + (14843919350212818879) * (41231686041600000000000)) * (41231686041600000000000) = (-664604607090777716303) * (41231686041600000000000) * (1717986918400000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-1020858671495885369399) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14843919350212818879) (1717986918400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-664604607090777716303) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3323023039331963389447) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-664604607090777716303) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-3323023039331963389447 : Int) * (103079215104000000000000) + (2377103973068394224287) * (206158430208000000000000)) * (206158430208000000000000) = (1431184906804825059127) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-3323023039331963389447) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2377103973068394224287) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1431184906804825059127) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-664604607090777716303 : Int) * (10307921510400000000000) + (237710397466214422427) * (41231686041600000000000)) * (2748779069440000000000) = (19082465518271998227) * (41231686041600000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-664604607090777716303) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (237710397466214422427) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19082465518271998227) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1431184906804825059127) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (19082465518271998227) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1431184906804825059127 : Int) * (51539607552000000000000) + (1800589782262043708989) * (206158430208000000000000)) * (206158430208000000000000) = (8633544035852999895083) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1431184906804825059127) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1800589782262043708989) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((19082465518271998227 : Int) * (103079215104000000000000) + (3601179565180337417971) * (2748779069440000000000)) * (206158430208000000000000) = (8633544044231074702967) * (2748779069440000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (19082465518271998227) (2748779069440000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3601179565180337417971) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (8633544035852999895083)) * (103079215104000000000000) = (8633544035852999895083) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (8633544044231074702967)) * (103079215104000000000000) = (8633544044231074702967) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (103877372788551315465175040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (4986113893850463142328401920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-26932196859544089100347435250823512662589449647039 : Int) * (103079215104000000000000) - (8633544044231074702967) * (103877372788551315465175040000000000000000000000000)) * (4986113893850463142328401920000000000000000000000000) = (-1710364402494014589968737680038047605514800174854747) * (103877372788551315465175040000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-26932196859544089100347435250823512662589449647039) (103877372788551315465175040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8633544044231074702967) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1710364402494014589968737680038047605514800174854747) (4986113893850463142328401920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (12984671598568914433146880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (4986113893850463142328401920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-3366524605864776578062059569386944937990090168957 : Int) * (103079215104000000000000) - (8633544035852999895083) * (12984671598568914433146880000000000000000000000000)) * (4986113893850463142328401920000000000000000000000000) = (-1710364401482711039777648567487965538092006880738863) * (12984671598568914433146880000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-3366524605864776578062059569386944937990090168957) (12984671598568914433146880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8633544035852999895083) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1710364401482711039777648567487965538092006880738863) (4986113893850463142328401920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1710364402494014589968737680038047605514800174854747) (4986113893850463142328401920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1710364401482711039777648567487965538092006880738863) (4986113893850463142328401920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (-3960732924013983565681) * (1)) * (103079215104000000000000) = (-3960732924013983565681) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (-7921465847298421427407) * (1)) * (206158430208000000000000) = (-7921465847298421427407) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-3960732924013983565681 : Int) * (164926744166400000000000) + (23525874660577166792009) * (103079215104000000000000)) * (824633720832000000000000) = (85943509910773965434597) * (103079215104000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-3960732924013983565681) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23525874660577166792009) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (85943509910773965434597) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-7921465847298421427407 : Int) * (109951162777600000000000) + (15683916442188862197747) * (206158430208000000000000)) * (1649267441664000000000000) = (171887019854445561546949) * (206158430208000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-7921465847298421427407) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15683916442188862197747) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (171887019854445561546949) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (85943509910773965434597) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (171887019854445561546949) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((85943509910773965434597 : Int) * (549755813888000000000000) + (2628577571393064604423) * (824633720832000000000000)) * (1649267441664000000000000) = (179772752535727124682463) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (85943509910773965434597) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2628577571393064604423) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((171887019854445561546949 : Int) * (274877906944000000000000) + (1314288785985210929487) * (1649267441664000000000000)) * (1649267441664000000000000) = (179772752570356827123871) * (1649267441664000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (171887019854445561546949) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1314288785985210929487) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((179772752535727124682463 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (179772752535727124682463) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((179772752570356827123871 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (179772752570356827123871) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (4986113893850463142328401920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (26592607433869136759084810240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-1710364402494014589968737680038047605514800174854747 : Int) * (1649267441664000000000000) - (179772752570356827123871) * (4986113893850463142328401920000000000000000000000000)) * (26592607433869136759084810240000000000000000000000000) = (-12020579635415527476826211646808403982315551697532609) * (4986113893850463142328401920000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1710364402494014589968737680038047605514800174854747) (4986113893850463142328401920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (179772752570356827123871) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12020579635415527476826211646808403982315551697532609) (26592607433869136759084810240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (4986113893850463142328401920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (26592607433869136759084810240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-1710364401482711039777648567487965538092006880738863 : Int) * (1649267441664000000000000) - (179772752535727124682463) * (4986113893850463142328401920000000000000000000000000)) * (26592607433869136759084810240000000000000000000000000) = (-12020579629463543016475756125154378764880263503914561) * (4986113893850463142328401920000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1710364401482711039777648567487965538092006880738863) (4986113893850463142328401920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (179772752535727124682463) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12020579629463543016475756125154378764880263503914561) (26592607433869136759084810240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12020579635415527476826211646808403982315551697532609) (26592607433869136759084810240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-12020579629463543016475756125154378764880263503914561) (26592607433869136759084810240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (274877906944) - (-86105236513) * (51539607552000000000000)) * (51539607552000000000000) = (20606745416612958314171) * (51539607552000000000000) * (274877906944) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-86105236513) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (68719476736) - (-21526309133) * (103079215104000000000000)) * (103079215104000000000000) = (41213490840435469454039) * (103079215104000000000000) * (68719476736) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-21526309133) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G033082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20606745416612958314171)) * (25769803776000000000000) = (20606745416612958314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41213490840435469454039)) * (51539607552000000000000) = (41213490840435469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G033082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (26592607433869136759084810240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (79777822301607410277254430720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-12020579635415527476826211646808403982315551697532609 : Int) * (51539607552000000000000) - (41213490840435469454039) * (26592607433869136759084810240000000000000000000000000)) * (79777822301607410277254430720000000000000000000000000) = (-99855832514349683678164454303601865212696616030097827) * (26592607433869136759084810240000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-12020579635415527476826211646808403982315551697532609) (26592607433869136759084810240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41213490840435469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-99855832514349683678164454303601865212696616030097827) (79777822301607410277254430720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (26592607433869136759084810240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (79777822301607410277254430720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-12020579629463543016475756125154378764880263503914561 : Int) * (25769803776000000000000) - (20606745416612958314171) * (26592607433869136759084810240000000000000000000000000)) * (79777822301607410277254430720000000000000000000000000) = (-99855832485334110511063948344728440299126024886743683) * (26592607433869136759084810240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-12020579629463543016475756125154378764880263503914561) (26592607433869136759084810240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20606745416612958314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-99855832485334110511063948344728440299126024886743683) (79777822301607410277254430720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G033082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-99855832514349683678164454303601865212696616030097827) (79777822301607410277254430720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-99855832485334110511063948344728440299126024886743683) (79777822301607410277254430720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G033082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-99855832514349683678164454303601865212696616030097827) (79777822301607410277254430720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-99855832485334110511063948344728440299126024886743683) (79777822301607410277254430720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G033082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G033082FS48.v))) q11EdgeS005G033082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082E0.g q11EdgeS005G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F00.g q11EdgeS005G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P00.g q11EdgeS005G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P01.g q11EdgeS005G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P02.g q11EdgeS005G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P03.g q11EdgeS005G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P04.g q11EdgeS005G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P05.g q11EdgeS005G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P06.g q11EdgeS005G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082P07.g q11EdgeS005G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F01.g q11EdgeS005G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F02.g q11EdgeS005G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F03.g q11EdgeS005G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G033082F04.g q11EdgeS005G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G033082FS48.v))) = q11EdgeS005G033082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G033082DCore_exact : q11DIcore q11EdgeS005G033082Xp q11EdgeS005G033082Yp q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 = q11EdgeS005G033082D := by
  refine q11DICore082_exact q11EdgeS005G033082Xp q11EdgeS005G033082Yp q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 q11EdgeGlobals082L11 q11EdgeS005G033082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G033082Xp = N3.frac (-15889237735338600000) (39626072993679548441) := by simp only [q11EdgeS005G033082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G033082Yp = N3.frac (-8616370715552616592989) (7925214598735909688200) := by simp only [q11EdgeS005G033082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G033082FS48.c0 = N3.frac (-46634254179826654620579851005644572428017590566084062208430274748314551221507765199676310694028521716056608555165258385906811521408602566901223381375648448777549586167644427166487003362267573863202236593961816388956433112370280086839050978190406697444445226308922515806016518680646966458861094282782520503612199035848408180695630800424141753053429771933436815825655346403459481216525133240825591717006589807994123767368258710276368702077199692031621088931681623465699582881099955540275215397406638034255880849636754214481614451171445987499283401442282047270917372757260485639607777728440687976135199641586791641588971650702676006019881530762055170325578709516801968127027144732723798964168977416793812793281824901403245933101039990134144909642205313383442571905806475067591794540890176369601814106753864599650121172453404561270048203725304152639473724509454521921461287857174314894238375355009437673828474373737250081906124734371458897310079) (50476552986187330127230444462343588662279111436831323825584974616118347039811992555093876593459778513420074816881954546687075650465574497019985663416599760387999051698612664085147888626830861745054006619288800584419068528201666254002367777564808556788580615302901679660287184706910609091296937962007353126116623414457257775905792614433262703036906223900196039676229687646585773883008168748798122723011818810986377113118136597137991986349320340152261131657860391295116966005775678697274063743850375003592239315877701949142876346626232387952876557634554190593519202720831860209283132150334509261414414215672348837451633790189562531855775145254396470693757351108579150224751908814676869389739514053970605536638824207934626181136715955288874050249800611579176075298687579989826562623447690286415565808488803132173993529751696877665803571620488653917472096269802818619041529895562146011995224682844615384528590462153776106652723265628541102689921) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G033082FS48.c1 = N3.frac (1994767978252333586882329939920719632383876733577753306031854111329973992080505160818780306767321335929310866030582735574299291925850826224919262734057703618071102710040806177991613013792710799251914293932612327413949188099165526794039684813046270003878528922599264369899482603014855774932812521878943721566374778497545643505048396490830310723063283568847744098602267135077141707937075993997627911692896325395017073651953202512411133839925304915301494351770467996689093971465990605692474613545486299751010302320034580851106947333002483313544679182690430908362667256793534399183929097954334535039975083502911828385834125938827107720478715012871432491182126699037077231904701681803888650117577288341693684257481708805868041397838314934189474895283674524577271659762021913940227890669111612950303265548649353048458155007834523460221420443508261376364583781040009451623098067393771016051393936473675772466444859906716501092803288466689569534146819817159090278036839) (2000187573099992527282239063918571464359161964416856192225214201148000199539503290187323732333689020230128898050285348951445778748295873425716154951979002276418261524516644374563530439668553204745405965892581163364552452965490172914334310785123910692928081562086774686652751003727942673357682011054247296638379868099365215932138301213804681931692366569557345005134376848073554292121629058870112609506948937925986006110624164869792215717937394911007262255631217722306841473717813408804172059493999315729636858010250676924637590803586956801207012146082500221678833867710690333245529899621168599539998889529663566239805515096455272349081071967440496938676587814514731871702056077266800695393333173671546664642733298793561788196467381207893886451258528983625079824744533971813115322255173185097913035037756913162025165120675211883882176519355951230568999593255736217996425544109912709193830775990901726337012466378510155161284233081564805582853822182840909721963161) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G033082FS48.s0 = N3.frac (-19316540540653164972759590744463591232230727204814258098219601609426897602305664716911634701109019927975058800178091561771346990791384915495162924198532086045936487047773279478210169335413673213521859324327694945280275626752766080732097744385179969111877308205970594286547338933396959599423903180083608461980687496608511741184548308773267219141254419214081068042403149345919044569782392045829426333980623162615228303972961479940480720628512203008552330355269383541776017393036095636415922767654251820178007773658523648844757525267129082101861599971035694994159452437949253246922143204182269659041798046748694689673036291437531786699049410952320651684899869358118335125858785640046155483874863862667981475142962300070466414314738233699071315732791192929281723851268180360460055325652831446767414043117141056251289706068727641774280389871911348221810602526825155891478400716214083642387485067244198644475584797342311701052791259038496000000000) (50476552986187330127230444462343588662279111436831323825584974616118347039811992555093876593459778513420074816881954546687075650465574497019985663416599760387999051698612664085147888626830861745054006619288800584419068528201666254002367777564808556788580615302901679660287184706910609091296937962007353126116623414457257775905792614433262703036906223900196039676229687646585773883008168748798122723011818810986377113118136597137991986349320340152261131657860391295116966005775678697274063743850375003592239315877701949142876346626232387952876557634554190593519202720831860209283132150334509261414414215672348837451633790189562531855775145254396470693757351108579150224751908814676869389739514053970605536638824207934626181136715955288874050249800611579176075298687579989826562623447690286415565808488803132173993529751696877665803571620488653917472096269802818619041529895562146011995224682844615384528590462153776106652723265628541102689921) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G033082FS48.s1 = N3.frac (147142925493329607437948535512782742467720212546740967868285088951003403825169019109960013015158159175581787533889138492258358192291782417061838539499100468501895511506468744488421995146182473445166466597920987689197767558225672601391540941448683917834098466554050030569969013248743616956946577422376412172465414815275991773656438495155844754223890031829423086228895259541921143973546209280372435763595813815174532224901554943578005942330370666081703766879343204471318489876384313867232538671116480522909125665769376522853187546286300220645899675527903426873620426524178026484789973432131042189282710541363681962413119765553252648901563841635087657630401208259531162164200537433158798527204090655896730007244394087179910203839085206708247646171436268240100219871558435678482097597535258850300741971284255346959277485151935716816242457723789117633522892265807418020678334432312378768966063510672871083325275177582843730336960530522823015293993555696918000000000) (2000187573099992527282239063918571464359161964416856192225214201148000199539503290187323732333689020230128898050285348951445778748295873425716154951979002276418261524516644374563530439668553204745405965892581163364552452965490172914334310785123910692928081562086774686652751003727942673357682011054247296638379868099365215932138301213804681931692366569557345005134376848073554292121629058870112609506948937925986006110624164869792215717937394911007262255631217722306841473717813408804172059493999315729636858010250676924637590803586956801207012146082500221678833867710690333245529899621168599539998889529663566239805515096455272349081071967440496938676587814514731871702056077266800695393333173671546664642733298793561788196467381207893886451258528983625079824744533971813115322255173185097913035037756913162025165120675211883882176519355951230568999593255736217996425544109912709193830775990901726337012466378510155161284233081564805582853822182840909721963161) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G033082FS48.v.lo = N3.frac (-21526309133) (68719476736) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G033082FS48.v.hi = N3.frac (-86105236513) (274877906944) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G033082FS48.d.lo = N3.frac (1525097373) (34359738368) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G033082FS48.d.hi = N3.frac (48803116821) (1099511627776) := by simp only [q11LiteralS005G033082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G033082P00.g.lo = N3.frac (167172029919) (549755813888) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G033082P00.g.hi = N3.frac (334344059841) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G033082P00.l.lo = N3.frac (-1561451054189) (2199023255552) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G033082P00.l.hi = N3.frac (-1561451054187) (2199023255552) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G033082P00.a.lo = N3.frac (-826408421197) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G033082P00.a.hi = N3.frac (-826408421195) (1099511627776) := by simp only [q11EdgeS005G033082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G033082PE.getD 0 dflt).g.lo = q11EdgeS005G033082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G033082PE.getD 0 dflt).g.lo = N3.frac (167172029919) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G033082PE.getD 0 dflt).g.hi = q11EdgeS005G033082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G033082PE.getD 0 dflt).g.hi = N3.frac (334344059841) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G033082PE.getD 0 dflt).l.lo = q11EdgeS005G033082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G033082PE.getD 0 dflt).l.lo = N3.frac (-1561451054189) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G033082PE.getD 0 dflt).l.hi = q11EdgeS005G033082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G033082PE.getD 0 dflt).l.hi = N3.frac (-1561451054187) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G033082PE.getD 0 dflt).a.lo = q11EdgeS005G033082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G033082PE.getD 0 dflt).a.lo = N3.frac (-826408421197) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G033082PE.getD 0 dflt).a.hi = q11EdgeS005G033082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G033082PE.getD 0 dflt).a.hi = N3.frac (-826408421195) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-15889237735338600000 : Int) * 1 < (0 : Int) * 39626072993679548441 := by decide +kernel
  have hBridge38 : q11EdgeS005G033082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-15889237735338600000 : Int) * (-1561451054187 : Int) * (1361541500614099802065142284288 : Int) = (387660422063629960521761221875 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) = N3.frac (387660422063629960521761221875) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (104733961585699984774241714176 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-15889237735338600000 : Int) * (-1561451054189 : Int) * (104733961585699984774241714176 : Int) = (29820032466471269169306965625 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) = N3.frac (29820032466471269169306965625) (104733961585699984774241714176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (7925214598735909688200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-8616370715552616592989 : Int) * 1 < (0 : Int) * 7925214598735909688200 := by decide +kernel
  have hBridge52 : q11EdgeS005G033082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-8616370715552616592989 : Int) * (-826408421195 : Int) * (1742773120786047746643382123888640 : Int) = (1424128263894134062112639879200371 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi) = N3.frac (1424128263894134062112639879200371) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-8616370715552616592989 : Int) * (-826408421197 : Int) * (8713865603930238733216910619443200 : Int) = (7120641319487903051994304629187833 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo) = N3.frac (7120641319487903051994304629187833) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((387660422063629960521761221875 : Int) * 1742773120786047746643382123888640 + (1424128263894134062112639879200371 : Int) * 1361541500614099802065142284288) * (1742773120786047746643382123888640 : Int) = (1920333604135580411580494243200371 : Int) * 1361541500614099802065142284288 * 1742773120786047746643382123888640 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) = N3.frac (1920333604135580411580494243200371) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (104733961585699984774241714176 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((29820032466471269169306965625 : Int) * 8713865603930238733216910619443200 + (7120641319487903051994304629187833 : Int) * 104733961585699984774241714176) * (8713865603930238733216910619443200 : Int) = (9601668020698312646880644169187833 : Int) * 104733961585699984774241714176 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) = N3.frac (9601668020698312646880644169187833) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G033082P01.g.lo = N3.frac (105006050571) (274877906944) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G033082P01.g.hi = N3.frac (420024202691) (1099511627776) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G033082P01.l.lo = N3.frac (-1182200674661) (2199023255552) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G033082P01.l.hi = N3.frac (-295550168225) (549755813888) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G033082P01.a.lo = N3.frac (-499505091197) (549755813888) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G033082P01.a.hi = N3.frac (-124876272799) (137438953472) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G033082PE.getD 1 dflt).g.lo = q11EdgeS005G033082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G033082PE.getD 1 dflt).g.lo = N3.frac (105006050571) (274877906944) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G033082PE.getD 1 dflt).g.hi = q11EdgeS005G033082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G033082PE.getD 1 dflt).g.hi = N3.frac (420024202691) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G033082PE.getD 1 dflt).l.lo = q11EdgeS005G033082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G033082PE.getD 1 dflt).l.lo = N3.frac (-1182200674661) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G033082PE.getD 1 dflt).l.hi = q11EdgeS005G033082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G033082PE.getD 1 dflt).l.hi = N3.frac (-295550168225) (549755813888) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G033082PE.getD 1 dflt).a.lo = q11EdgeS005G033082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G033082PE.getD 1 dflt).a.lo = N3.frac (-499505091197) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G033082PE.getD 1 dflt).a.hi = q11EdgeS005G033082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G033082PE.getD 1 dflt).a.hi = N3.frac (-124876272799) (137438953472) := hBridge89.trans hBridge78
  have hInt91 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (26183490396424996193560428544 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-15889237735338600000 : Int) * (-295550168225 : Int) * (26183490396424996193560428544 : Int) = (5644311160632621703528828125 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge95 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) = N3.frac (5644311160632621703528828125) (26183490396424996193560428544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-15889237735338600000 : Int) * (-1182200674661 : Int) * (1361541500614099802065142284288 : Int) = (293504180790098635644925228125 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) = N3.frac (293504180790098635644925228125) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8616370715552616592989 : Int) * (-124876272799 : Int) * (1089233200491279841652113827430400 : Int) = (1075980260012663381704348314806211 : Int) * 7925214598735909688200 * 137438953472 := by decide +kernel
  have hBridge105 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi) = N3.frac (1075980260012663381704348314806211) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-8616370715552616592989 : Int) * (-499505091197 : Int) * (4356932801965119366608455309721600 : Int) = (4303921040059269897532945875817833 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo) = N3.frac (4303921040059269897532945875817833) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (26183490396424996193560428544 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((5644311160632621703528828125 : Int) * 1089233200491279841652113827430400 + (1075980260012663381704348314806211 : Int) * 26183490396424996193560428544) * (1089233200491279841652113827430400 : Int) = (1310783604294980444571147564806211 : Int) * 26183490396424996193560428544 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) = N3.frac (1310783604294980444571147564806211) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((293504180790098635644925228125 : Int) * 4356932801965119366608455309721600 + (4303921040059269897532945875817833 : Int) * 1361541500614099802065142284288) * (4356932801965119366608455309721600 : Int) = (5243134418587585531596706605817833 : Int) * 1361541500614099802065142284288 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) = N3.frac (5243134418587585531596706605817833) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G033082P02.g.lo = N3.frac (120651252515) (274877906944) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G033082P02.g.hi = N3.frac (241302505031) (549755813888) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G033082P02.l.lo = N3.frac (-206358317331) (549755813888) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G033082P02.l.hi = N3.frac (-412716634661) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G033082P02.a.lo = N3.frac (-1122266942015) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G033082P02.a.hi = N3.frac (-1122266942013) (1099511627776) := by simp only [q11EdgeS005G033082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G033082PE.getD 2 dflt).g.lo = q11EdgeS005G033082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G033082PE.getD 2 dflt).g.lo = N3.frac (120651252515) (274877906944) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G033082PE.getD 2 dflt).g.hi = q11EdgeS005G033082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G033082PE.getD 2 dflt).g.hi = N3.frac (241302505031) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G033082PE.getD 2 dflt).l.lo = q11EdgeS005G033082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G033082PE.getD 2 dflt).l.lo = N3.frac (-206358317331) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G033082PE.getD 2 dflt).l.hi = q11EdgeS005G033082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G033082PE.getD 2 dflt).l.hi = N3.frac (-412716634661) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G033082PE.getD 2 dflt).a.lo = q11EdgeS005G033082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G033082PE.getD 2 dflt).a.lo = N3.frac (-1122266942015) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G033082PE.getD 2 dflt).a.hi = q11EdgeS005G033082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G033082PE.getD 2 dflt).a.hi = N3.frac (-1122266942013) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-15889237735338600000 : Int) * (-412716634661 : Int) * (680770750307049901032571142144 : Int) = (102464886335273687270800228125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) = N3.frac (102464886335273687270800228125) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-15889237735338600000 : Int) * (-206358317331 : Int) * (340385375153524950516285571072 : Int) = (51232443167760978305207446875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) = N3.frac (51232443167760978305207446875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-8616370715552616592989 : Int) * (-1122266942013 : Int) * (8713865603930238733216910619443200 : Int) = (9669868014193599683214407685346857 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi) = N3.frac (9669868014193599683214407685346857) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-8616370715552616592989 : Int) * (-1122266942015 : Int) * (1742773120786047746643382123888640 : Int) = (1933973602842166484929102583706567 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo) = N3.frac (1933973602842166484929102583706567) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((102464886335273687270800228125 : Int) * 8713865603930238733216910619443200 + (9669868014193599683214407685346857 : Int) * 680770750307049901032571142144) * (8713865603930238733216910619443200 : Int) = (10981418559285102880280650605346857 : Int) * 680770750307049901032571142144 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) = N3.frac (10981418559285102880280650605346857) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((51232443167760978305207446875 : Int) * 1742773120786047746643382123888640 + (1933973602842166484929102583706567 : Int) * 340385375153524950516285571072) * (1742773120786047746643382123888640 : Int) = (2196283711861102693851764711706567 : Int) * 340385375153524950516285571072 * 1742773120786047746643382123888640 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) = N3.frac (2196283711861102693851764711706567) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G033082P03.g.lo = N3.frac (261940934589) (549755813888) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G033082P03.g.hi = N3.frac (261940934591) (549755813888) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G033082P03.l.lo = N3.frac (-250467678335) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G033082P03.l.hi = N3.frac (-62616919583) (274877906944) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G033082P03.a.lo = N3.frac (-1212599318289) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G033082P03.a.hi = N3.frac (-1212599318287) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G033082PE.getD 3 dflt).g.lo = q11EdgeS005G033082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G033082PE.getD 3 dflt).g.lo = N3.frac (261940934589) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G033082PE.getD 3 dflt).g.hi = q11EdgeS005G033082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G033082PE.getD 3 dflt).g.hi = N3.frac (261940934591) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G033082PE.getD 3 dflt).l.lo = q11EdgeS005G033082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G033082PE.getD 3 dflt).l.lo = N3.frac (-250467678335) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G033082PE.getD 3 dflt).l.hi = q11EdgeS005G033082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G033082PE.getD 3 dflt).l.hi = N3.frac (-62616919583) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G033082PE.getD 3 dflt).a.lo = q11EdgeS005G033082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G033082PE.getD 3 dflt).a.lo = N3.frac (-1212599318289) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G033082PE.getD 3 dflt).a.hi = q11EdgeS005G033082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G033082PE.getD 3 dflt).a.hi = N3.frac (-1212599318287) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-15889237735338600000 : Int) * (-62616919583 : Int) * (170192687576762475258142785536 : Int) = (15545861273576033648059434375 : Int) * 39626072993679548441 * 274877906944 := by decide +kernel
  have hBridge191 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) = N3.frac (15545861273576033648059434375) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-15889237735338600000 : Int) * (-250467678335 : Int) * (680770750307049901032571142144 : Int) = (62183445095048942611081734375 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) = N3.frac (62183445095048942611081734375) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-8616370715552616592989 : Int) * (-1212599318287 : Int) * (8713865603930238733216910619443200 : Int) = (10448205255787173269137545943689843 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi) = N3.frac (10448205255787173269137545943689843) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-8616370715552616592989 : Int) * (-1212599318289 : Int) * (8713865603930238733216910619443200 : Int) = (10448205255804406010568651176875821 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo) = N3.frac (10448205255804406010568651176875821) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((15545861273576033648059434375 : Int) * 8713865603930238733216910619443200 + (10448205255787173269137545943689843 : Int) * 170192687576762475258142785536) * (8713865603930238733216910619443200 : Int) = (11244153352994266191918188983689843 : Int) * 170192687576762475258142785536 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) = N3.frac (11244153352994266191918188983689843) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((62183445095048942611081734375 : Int) * 8713865603930238733216910619443200 + (10448205255804406010568651176875821 : Int) * 680770750307049901032571142144) * (8713865603930238733216910619443200 : Int) = (11244153353021032475990497376875821 : Int) * 680770750307049901032571142144 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) = N3.frac (11244153353021032475990497376875821) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G033082P04.g.lo = N3.frac (136472235779) (274877906944) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G033082P04.g.hi = N3.frac (272944471559) (549755813888) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G033082P04.l.lo = N3.frac (-208368883021) (2199023255552) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G033082P04.l.hi = N3.frac (-208368883019) (2199023255552) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G033082P04.a.lo = N3.frac (-640398262193) (549755813888) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G033082P04.a.hi = N3.frac (-40024891387) (34359738368) := by simp only [q11EdgeS005G033082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G033082PE.getD 4 dflt).g.lo = q11EdgeS005G033082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G033082PE.getD 4 dflt).g.lo = N3.frac (136472235779) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G033082PE.getD 4 dflt).g.hi = q11EdgeS005G033082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G033082PE.getD 4 dflt).g.hi = N3.frac (272944471559) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G033082PE.getD 4 dflt).l.lo = q11EdgeS005G033082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G033082PE.getD 4 dflt).l.lo = N3.frac (-208368883021) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G033082PE.getD 4 dflt).l.hi = q11EdgeS005G033082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G033082PE.getD 4 dflt).l.hi = N3.frac (-208368883019) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G033082PE.getD 4 dflt).a.lo = q11EdgeS005G033082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G033082PE.getD 4 dflt).a.lo = N3.frac (-640398262193) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G033082PE.getD 4 dflt).a.hi = q11EdgeS005G033082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G033082PE.getD 4 dflt).a.hi = N3.frac (-40024891387) (34359738368) := hBridge233.trans hBridge222
  have hInt235 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-15889237735338600000 : Int) * (-208368883019 : Int) * (1361541500614099802065142284288 : Int) = (51731604983372644152425521875 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) = N3.frac (51731604983372644152425521875) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (104733961585699984774241714176 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-15889237735338600000 : Int) * (-208368883021 : Int) * (104733961585699984774241714176 : Int) = (3979354229528398679358065625 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) = N3.frac (3979354229528398679358065625) (104733961585699984774241714176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (20946792317139996954848342835200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-8616370715552616592989 : Int) * (-40024891387 : Int) * (20946792317139996954848342835200 : Int) = (26528407849240073139849131591211 : Int) * 7925214598735909688200 * 34359738368 := by decide +kernel
  have hBridge249 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi) = N3.frac (26528407849240073139849131591211) (20946792317139996954848342835200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-8616370715552616592989 : Int) * (-640398262193 : Int) * (4356932801965119366608455309721600 : Int) = (5517908832650551583804171987564877 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo) = N3.frac (5517908832650551583804171987564877) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (20946792317139996954848342835200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((51731604983372644152425521875 : Int) * 20946792317139996954848342835200 + (26528407849240073139849131591211 : Int) * 1361541500614099802065142284288) * (272308300122819960413028456857600 : Int) = (355215623036795479648523815060743 : Int) * 1361541500614099802065142284288 * 20946792317139996954848342835200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) = N3.frac (355215623036795479648523815060743) (272308300122819960413028456857600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (104733961585699984774241714176 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((3979354229528398679358065625 : Int) * 4356932801965119366608455309721600 + (5517908832650551583804171987564877 : Int) * 104733961585699984774241714176) * (4356932801965119366608455309721600 : Int) = (5683449968598932968865467517564877 : Int) * 104733961585699984774241714176 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) = N3.frac (5683449968598932968865467517564877) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G033082P05.g.lo = N3.frac (275261540913) (549755813888) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G033082P05.g.hi = N3.frac (137630770457) (274877906944) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G033082P05.l.lo = N3.frac (13910791437) (549755813888) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G033082P05.l.hi = N3.frac (27821582875) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G033082P05.a.lo = N3.frac (-1333730534625) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G033082P05.a.hi = N3.frac (-1333730534623) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G033082PE.getD 5 dflt).g.lo = q11EdgeS005G033082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G033082PE.getD 5 dflt).g.lo = N3.frac (275261540913) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G033082PE.getD 5 dflt).g.hi = q11EdgeS005G033082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G033082PE.getD 5 dflt).g.hi = N3.frac (137630770457) (274877906944) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G033082PE.getD 5 dflt).l.lo = q11EdgeS005G033082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G033082PE.getD 5 dflt).l.lo = N3.frac (13910791437) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G033082PE.getD 5 dflt).l.hi = q11EdgeS005G033082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G033082PE.getD 5 dflt).l.hi = N3.frac (27821582875) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G033082PE.getD 5 dflt).a.lo = q11EdgeS005G033082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G033082PE.getD 5 dflt).a.lo = N3.frac (-1333730534625) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G033082PE.getD 5 dflt).a.hi = q11EdgeS005G033082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G033082PE.getD 5 dflt).a.hi = N3.frac (-1333730534623) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-15889237735338600000 : Int) * (27821582875 : Int) * (680770750307049901032571142144 : Int) = (-6907246007410940251351171875 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) = N3.frac (-6907246007410940251351171875) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-15889237735338600000 : Int) * (13910791437 : Int) * (340385375153524950516285571072 : Int) = (-3453623003581335455868253125 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge292 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) = N3.frac (-3453623003581335455868253125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-8616370715552616592989 : Int) * (-1333730534623 : Int) * (8713865603930238733216910619443200 : Int) = (11491916720963952389453759763558147 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi) = N3.frac (11491916720963952389453759763558147) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (348554624157209549328676424777728 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-8616370715552616592989 : Int) * (-1333730534625 : Int) * (348554624157209549328676424777728 : Int) = (459676668839247405235394599869765 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo) = N3.frac (459676668839247405235394599869765) (348554624157209549328676424777728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-6907246007410940251351171875 : Int) * 8713865603930238733216910619443200 + (11491916720963952389453759763558147 : Int) * 680770750307049901032571142144) * (8713865603930238733216910619443200 : Int) = (11403503972069092354236464763558147 : Int) * 680770750307049901032571142144 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) = N3.frac (11403503972069092354236464763558147) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (348554624157209549328676424777728 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (348554624157209549328676424777728 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-3453623003581335455868253125 : Int) * 348554624157209549328676424777728 + (459676668839247405235394599869765 : Int) * 340385375153524950516285571072) * (348554624157209549328676424777728 : Int) = (456140158883580117728585508669765 : Int) * 340385375153524950516285571072 * 348554624157209549328676424777728 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) = N3.frac (456140158883580117728585508669765) (348554624157209549328676424777728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G033082P06.g.lo = N3.frac (67430944411) (137438953472) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G033082P06.g.hi = N3.frac (539447555301) (1099511627776) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G033082P06.l.lo = N3.frac (294970088743) (2199023255552) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G033082P06.l.hi = N3.frac (73742522191) (549755813888) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G033082P06.a.lo = N3.frac (-343957257539) (274877906944) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G033082P06.a.hi = N3.frac (-687914515077) (549755813888) := by simp only [q11EdgeS005G033082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G033082PE.getD 6 dflt).g.lo = q11EdgeS005G033082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G033082PE.getD 6 dflt).g.lo = N3.frac (67430944411) (137438953472) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G033082PE.getD 6 dflt).g.hi = q11EdgeS005G033082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G033082PE.getD 6 dflt).g.hi = N3.frac (539447555301) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G033082PE.getD 6 dflt).l.lo = q11EdgeS005G033082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G033082PE.getD 6 dflt).l.lo = N3.frac (294970088743) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G033082PE.getD 6 dflt).l.hi = q11EdgeS005G033082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G033082PE.getD 6 dflt).l.hi = N3.frac (73742522191) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G033082PE.getD 6 dflt).a.lo = q11EdgeS005G033082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G033082PE.getD 6 dflt).a.lo = N3.frac (-343957257539) (274877906944) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G033082PE.getD 6 dflt).a.hi = q11EdgeS005G033082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G033082PE.getD 6 dflt).a.hi = N3.frac (-687914515077) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (26183490396424996193560428544 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-15889237735338600000 : Int) * (73742522191 : Int) * (26183490396424996193560428544 : Int) = (-1408308252759953480046721875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) = N3.frac (-1408308252759953480046721875) (26183490396424996193560428544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-15889237735338600000 : Int) * (294970088743 : Int) * (1361541500614099802065142284288 : Int) = (-73232029138303924830521559375 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) = N3.frac (-73232029138303924830521559375) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-8616370715552616592989 : Int) * (-687914515077 : Int) * (4356932801965119366608455309721600 : Int) = (5927326482513041745644531812995153 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi) = N3.frac (5927326482513041745644531812995153) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-8616370715552616592989 : Int) * (-343957257539 : Int) * (2178466400982559683304227654860800 : Int) = (2963663241260829058180042214794071 : Int) * 7925214598735909688200 * 274877906944 := by decide +kernel
  have hBridge350 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo) = N3.frac (2963663241260829058180042214794071) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (26183490396424996193560428544 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-1408308252759953480046721875 : Int) * 4356932801965119366608455309721600 + (5927326482513041745644531812995153 : Int) * 26183490396424996193560428544) * (4356932801965119366608455309721600 : Int) = (5692983989253785486564757292995153 : Int) * 26183490396424996193560428544 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) = N3.frac (5692983989253785486564757292995153) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-73232029138303924830521559375 : Int) * 2178466400982559683304227654860800 + (2963663241260829058180042214794071 : Int) * 1361541500614099802065142284288) * (2178466400982559683304227654860800 : Int) = (2846491994639542778451207719794071 : Int) * 1361541500614099802065142284288 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) = N3.frac (2846491994639542778451207719794071) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G033082P07.g.lo = N3.frac (514091779571) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G033082P07.g.hi = N3.frac (514091779575) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G033082P07.l.lo = N3.frac (513161110313) (2199023255552) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G033082P07.l.hi = N3.frac (513161110317) (2199023255552) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G033082P07.a.lo = N3.frac (-1410016996761) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G033082P07.a.hi = N3.frac (-1410016996759) (1099511627776) := by simp only [q11EdgeS005G033082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G033082PE.getD 7 dflt).g.lo = q11EdgeS005G033082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G033082PE.getD 7 dflt).g.lo = N3.frac (514091779571) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G033082PE.getD 7 dflt).g.hi = q11EdgeS005G033082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G033082PE.getD 7 dflt).g.hi = N3.frac (514091779575) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G033082PE.getD 7 dflt).l.lo = q11EdgeS005G033082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G033082PE.getD 7 dflt).l.lo = N3.frac (513161110313) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G033082PE.getD 7 dflt).l.hi = q11EdgeS005G033082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G033082PE.getD 7 dflt).l.hi = N3.frac (513161110317) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G033082PE.getD 7 dflt).a.lo = q11EdgeS005G033082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G033082PE.getD 7 dflt).a.lo = N3.frac (-1410016996761) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G033082PE.getD 7 dflt).a.hi = q11EdgeS005G033082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G033082PE.getD 7 dflt).a.hi = N3.frac (-1410016996759) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-15889237735338600000 : Int) * (513161110317 : Int) * (1361541500614099802065142284288 : Int) = (-127402169974330165061692753125 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) = N3.frac (-127402169974330165061692753125) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-15889237735338600000 : Int) * (513161110313 : Int) * (1361541500614099802065142284288 : Int) = (-127402169973337087703234090625 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) = N3.frac (-127402169973337087703234090625) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-8616370715552616592989 : Int) * (-1410016996759 : Int) * (8713865603930238733216910619443200 : Int) = (12149229159305696301490540435122651 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi) = N3.frac (12149229159305696301490540435122651) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-8616370715552616592989 : Int) * (-1410016996761 : Int) * (8713865603930238733216910619443200 : Int) = (12149229159322929042921645668308629 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo) = N3.frac (12149229159322929042921645668308629) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-127402169974330165061692753125 : Int) * 8713865603930238733216910619443200 + (12149229159305696301490540435122651 : Int) * 1361541500614099802065142284288) * (8713865603930238733216910619443200 : Int) = (11333855271469983245095706815122651 : Int) * 1361541500614099802065142284288 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) = N3.frac (11333855271469983245095706815122651) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-127402169973337087703234090625 : Int) * 8713865603930238733216910619443200 + (12149229159322929042921645668308629 : Int) * 1361541500614099802065142284288) * (8713865603930238733216910619443200 : Int) = (11333855271493571681620947488308629 : Int) * 1361541500614099802065142284288 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) = N3.frac (11333855271493571681620947488308629) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G033082P08.g.lo = N3.frac (237839598773) (549755813888) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G033082P08.g.hi = N3.frac (475679197549) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G033082P08.l.lo = N3.frac (356624799157) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G033082P08.l.hi = N3.frac (178312399579) (549755813888) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G033082P08.a.lo = N3.frac (-1438281627543) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G033082P08.a.hi = N3.frac (-1438281627541) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G033082PE.getD 8 dflt).g.lo = q11EdgeS005G033082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G033082PE.getD 8 dflt).g.lo = N3.frac (237839598773) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G033082PE.getD 8 dflt).g.hi = q11EdgeS005G033082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G033082PE.getD 8 dflt).g.hi = N3.frac (475679197549) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G033082PE.getD 8 dflt).l.lo = q11EdgeS005G033082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G033082PE.getD 8 dflt).l.lo = N3.frac (356624799157) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G033082PE.getD 8 dflt).l.hi = q11EdgeS005G033082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G033082PE.getD 8 dflt).l.hi = N3.frac (178312399579) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G033082PE.getD 8 dflt).a.lo = q11EdgeS005G033082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G033082PE.getD 8 dflt).a.lo = N3.frac (-1438281627543) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G033082PE.getD 8 dflt).a.hi = q11EdgeS005G033082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G033082PE.getD 8 dflt).a.hi = N3.frac (-1438281627541) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-15889237735338600000 : Int) * (178312399579 : Int) * (340385375153524950516285571072 : Int) = (-44269501688584710813475771875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) = N3.frac (-44269501688584710813475771875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-15889237735338600000 : Int) * (356624799157 : Int) * (680770750307049901032571142144 : Int) = (-88539003376921152287336878125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) = N3.frac (-88539003376921152287336878125) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-8616370715552616592989 : Int) * (-1438281627541 : Int) * (8713865603930238733216910619443200 : Int) = (12392767696261628154585381289910049 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi) = N3.frac (12392767696261628154585381289910049) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-8616370715552616592989 : Int) * (-1438281627543 : Int) * (8713865603930238733216910619443200 : Int) = (12392767696278860896016486523096027 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo) = N3.frac (12392767696278860896016486523096027) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-44269501688584710813475771875 : Int) * 8713865603930238733216910619443200 + (12392767696261628154585381289910049 : Int) * 340385375153524950516285571072) * (8713865603930238733216910619443200 : Int) = (11259468453033859557760401529910049 : Int) * 340385375153524950516285571072 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi)) = N3.frac (11259468453033859557760401529910049) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-88539003376921152287336878125 : Int) * 8713865603930238733216910619443200 + (12392767696278860896016486523096027 : Int) * 680770750307049901032571142144) * (8713865603930238733216910619443200 : Int) = (11259468453054270146738574483096027 : Int) * 680770750307049901032571142144 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo)) = N3.frac (11259468453054270146738574483096027) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G033082F00.g.lo = N3.frac (-97752755601) (274877906944) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G033082F00.g.hi = N3.frac (-195505511201) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G033082F00.l.lo = N3.frac (-660683951047) (1099511627776) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G033082F00.l.hi = N3.frac (-330341975523) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G033082F00.a.lo = N3.frac (14715962469) (17179869184) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G033082F00.a.hi = N3.frac (470910799009) (549755813888) := by simp only [q11EdgeS005G033082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G033082FE.getD 0 dflt).g.lo = q11EdgeS005G033082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G033082FE.getD 0 dflt).g.lo = N3.frac (-97752755601) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G033082FE.getD 0 dflt).g.hi = q11EdgeS005G033082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G033082FE.getD 0 dflt).g.hi = N3.frac (-195505511201) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G033082FE.getD 0 dflt).l.lo = q11EdgeS005G033082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G033082FE.getD 0 dflt).l.lo = N3.frac (-660683951047) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G033082FE.getD 0 dflt).l.hi = q11EdgeS005G033082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G033082FE.getD 0 dflt).l.hi = N3.frac (-330341975523) (549755813888) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G033082FE.getD 0 dflt).a.lo = q11EdgeS005G033082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G033082FE.getD 0 dflt).a.lo = N3.frac (14715962469) (17179869184) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G033082FE.getD 0 dflt).a.hi = q11EdgeS005G033082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G033082FE.getD 0 dflt).a.hi = N3.frac (470910799009) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-15889237735338600000 : Int) * (-330341975523 : Int) * (340385375153524950516285571072 : Int) = (82013784110099246145579496875 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge479 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) = N3.frac (82013784110099246145579496875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-15889237735338600000 : Int) * (-660683951047 : Int) * (680770750307049901032571142144 : Int) = (164027568220446761630773659375 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) = N3.frac (164027568220446761630773659375) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-8616370715552616592989 : Int) * (470910799009 : Int) * (4356932801965119366608455309721600 : Int) = (-4057542018218631742785081337547901 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi) = N3.frac (-4057542018218631742785081337547901) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (805645858351538344417243955200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-8616370715552616592989 : Int) * (14715962469 : Int) * (805645858351538344417243955200 : Int) = (-750285136503331244835341849289 : Int) * 7925214598735909688200 * 17179869184 := by decide +kernel
  have hBridge494 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo) = N3.frac (-750285136503331244835341849289) (805645858351538344417243955200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((82013784110099246145579496875 : Int) * 4356932801965119366608455309721600 + (-4057542018218631742785081337547901 : Int) * 340385375153524950516285571072) * (4356932801965119366608455309721600 : Int) = (-3007765581609361392121663777547901 : Int) * 340385375153524950516285571072 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) = N3.frac (-3007765581609361392121663777547901) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (805645858351538344417243955200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (136154150061409980206514228428800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((164027568220446761630773659375 : Int) * 805645858351538344417243955200 + (-750285136503331244835341849289 : Int) * 680770750307049901032571142144) * (136154150061409980206514228428800 : Int) = (-93992674424973628051018040654841 : Int) * 680770750307049901032571142144 * 805645858351538344417243955200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) = N3.frac (-93992674424973628051018040654841) (136154150061409980206514228428800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G033082F01.g.lo = N3.frac (-27831338999) (68719476736) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G033082F01.g.hi = N3.frac (-445301423981) (1099511627776) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G033082F01.l.lo = N3.frac (831001280199) (2199023255552) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G033082F01.l.hi = N3.frac (831001280201) (2199023255552) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G033082F01.a.lo = N3.frac (726834258773) (549755813888) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G033082F01.a.hi = N3.frac (363417129387) (274877906944) := by simp only [q11EdgeS005G033082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G033082FE.getD 1 dflt).g.lo = q11EdgeS005G033082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G033082FE.getD 1 dflt).g.lo = N3.frac (-27831338999) (68719476736) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G033082FE.getD 1 dflt).g.hi = q11EdgeS005G033082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G033082FE.getD 1 dflt).g.hi = N3.frac (-445301423981) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G033082FE.getD 1 dflt).l.lo = q11EdgeS005G033082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G033082FE.getD 1 dflt).l.lo = N3.frac (831001280199) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G033082FE.getD 1 dflt).l.hi = q11EdgeS005G033082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G033082FE.getD 1 dflt).l.hi = N3.frac (831001280201) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G033082FE.getD 1 dflt).a.lo = q11EdgeS005G033082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G033082FE.getD 1 dflt).a.lo = N3.frac (726834258773) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G033082FE.getD 1 dflt).a.hi = q11EdgeS005G033082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G033082FE.getD 1 dflt).a.hi = N3.frac (363417129387) (274877906944) := hBridge521.trans hBridge510
  have hInt523 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-15889237735338600000 : Int) * (831001280201 : Int) * (1361541500614099802065142284288 : Int) = (-206312139054443978409547790625 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) = N3.frac (-206312139054443978409547790625) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-15889237735338600000 : Int) * (831001280199 : Int) * (1361541500614099802065142284288 : Int) = (-206312139053947439730318459375 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) = N3.frac (-206312139053947439730318459375) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (167574338537119975638786742681600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-8616370715552616592989 : Int) * (363417129387 : Int) * (167574338537119975638786742681600 : Int) = (-240872054706180233660052810005211 : Int) * 7925214598735909688200 * 274877906944 := by decide +kernel
  have hBridge537 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi) = N3.frac (-240872054706180233660052810005211) (167574338537119975638786742681600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-8616370715552616592989 : Int) * (726834258773 : Int) * (4356932801965119366608455309721600 : Int) = (-6262673422352069704445820443542497 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo) = N3.frac (-6262673422352069704445820443542497) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (167574338537119975638786742681600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-206312139054443978409547790625 : Int) * 167574338537119975638786742681600 + (-240872054706180233660052810005211 : Int) * 1361541500614099802065142284288) * (2178466400982559683304227654860800 : Int) = (-3461436133667453403035962995067743 : Int) * 1361541500614099802065142284288 * 167574338537119975638786742681600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) = N3.frac (-3461436133667453403035962995067743) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-206312139053947439730318459375 : Int) * 4356932801965119366608455309721600 + (-6262673422352069704445820443542497 : Int) * 1361541500614099802065142284288) * (4356932801965119366608455309721600 : Int) = (-6922872267324701511582839513542497 : Int) * 1361541500614099802065142284288 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) = N3.frac (-6922872267324701511582839513542497) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G033082F02.g.lo = N3.frac (276264102797) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G033082F02.g.hi = N3.frac (276264102877) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G033082F02.l.lo = N3.frac (981162082337) (1099511627776) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G033082F02.l.hi = N3.frac (1962324164739) (2199023255552) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G033082F02.a.lo = N3.frac (48897845361) (34359738368) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G033082F02.a.hi = N3.frac (782365525777) (549755813888) := by simp only [q11EdgeS005G033082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G033082FE.getD 2 dflt).g.lo = q11EdgeS005G033082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G033082FE.getD 2 dflt).g.lo = N3.frac (276264102797) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G033082FE.getD 2 dflt).g.hi = q11EdgeS005G033082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G033082FE.getD 2 dflt).g.hi = N3.frac (276264102877) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G033082FE.getD 2 dflt).l.lo = q11EdgeS005G033082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G033082FE.getD 2 dflt).l.lo = N3.frac (981162082337) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G033082FE.getD 2 dflt).l.hi = q11EdgeS005G033082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G033082FE.getD 2 dflt).l.hi = N3.frac (1962324164739) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G033082FE.getD 2 dflt).a.lo = q11EdgeS005G033082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G033082FE.getD 2 dflt).a.lo = N3.frac (48897845361) (34359738368) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G033082FE.getD 2 dflt).a.hi = q11EdgeS005G033082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G033082FE.getD 2 dflt).a.hi = N3.frac (782365525777) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-15889237735338600000 : Int) * (1962324164739 : Int) * (1361541500614099802065142284288 : Int) = (-487184924489651846692900396875 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) = N3.frac (-487184924489651846692900396875) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-15889237735338600000 : Int) * (981162082337 : Int) * (680770750307049901032571142144 : Int) = (-243592462236757169808973565625 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) = N3.frac (-243592462236757169808973565625) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-8616370715552616592989 : Int) * (782365525777 : Int) * (4356932801965119366608455309721600 : Int) = (-6741151405162868591881933396977453 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi) = N3.frac (-6741151405162868591881933396977453) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-8616370715552616592989 : Int) * (48897845361 : Int) * (272308300122819960413028456857600 : Int) = (-421321962822140763822898798774029 : Int) * 7925214598735909688200 * 34359738368 := by decide +kernel
  have hBridge590 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo) = N3.frac (-421321962822140763822898798774029) (272308300122819960413028456857600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-487184924489651846692900396875 : Int) * 4356932801965119366608455309721600 + (-6741151405162868591881933396977453 : Int) * 1361541500614099802065142284288) * (4356932801965119366608455309721600 : Int) = (-8300143163529754501299214666977453 : Int) * 1361541500614099802065142284288 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) = N3.frac (-8300143163529754501299214666977453) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-243592462236757169808973565625 : Int) * 272308300122819960413028456857600 + (-421321962822140763822898798774029 : Int) * 680770750307049901032571142144) * (272308300122819960413028456857600 : Int) = (-518758947716843631746488225024029 : Int) * 680770750307049901032571142144 * 272308300122819960413028456857600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) = N3.frac (-518758947716843631746488225024029) (272308300122819960413028456857600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G033082F03.g.lo = N3.frac (90964548849) (68719476736) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G033082F03.g.hi = N3.frac (1455432781763) (1099511627776) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G033082F03.l.lo = N3.frac (2712451858823) (2199023255552) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G033082F03.l.hi = N3.frac (2712451858927) (2199023255552) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G033082F03.a.lo = N3.frac (805935339829) (549755813888) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G033082F03.a.hi = N3.frac (402967669915) (274877906944) := by simp only [q11EdgeS005G033082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G033082FE.getD 3 dflt).g.lo = q11EdgeS005G033082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G033082FE.getD 3 dflt).g.lo = N3.frac (90964548849) (68719476736) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G033082FE.getD 3 dflt).g.hi = q11EdgeS005G033082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G033082FE.getD 3 dflt).g.hi = N3.frac (1455432781763) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G033082FE.getD 3 dflt).l.lo = q11EdgeS005G033082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G033082FE.getD 3 dflt).l.lo = N3.frac (2712451858823) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G033082FE.getD 3 dflt).l.hi = q11EdgeS005G033082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G033082FE.getD 3 dflt).l.hi = N3.frac (2712451858927) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G033082FE.getD 3 dflt).a.lo = q11EdgeS005G033082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G033082FE.getD 3 dflt).a.lo = N3.frac (805935339829) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G033082FE.getD 3 dflt).a.hi = q11EdgeS005G033082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G033082FE.getD 3 dflt).a.hi = N3.frac (402967669915) (274877906944) := hBridge617.trans hBridge606
  have hInt619 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-15889237735338600000 : Int) * (2712451858927 : Int) * (1361541500614099802065142284288 : Int) = (-673418631752378456402776284375 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) = N3.frac (-673418631752378456402776284375) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-15889237735338600000 : Int) * (2712451858823 : Int) * (1361541500614099802065142284288 : Int) = (-673418631726558445082851059375 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) = N3.frac (-673418631726558445082851059375) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-8616370715552616592989 : Int) * (402967669915 : Int) * (435693280196511936660845530972160 : Int) = (-694423766074015832011628651045187 : Int) * 7925214598735909688200 * 274877906944 := by decide +kernel
  have hBridge633 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi) = N3.frac (-694423766074015832011628651045187) (435693280196511936660845530972160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-8616370715552616592989 : Int) * (805935339829 : Int) * (4356932801965119366608455309721600 : Int) = (-6944237660731541949400733893858881 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo) = N3.frac (-6944237660731541949400733893858881) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-673418631752378456402776284375 : Int) * 435693280196511936660845530972160 + (-694423766074015832011628651045187 : Int) * 1361541500614099802065142284288) * (435693280196511936660845530972160 : Int) = (-909917728234776938060517062045187 : Int) * 1361541500614099802065142284288 * 435693280196511936660845530972160 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) = N3.frac (-909917728234776938060517062045187) (435693280196511936660845530972160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-673418631726558445082851059375 : Int) * 4356932801965119366608455309721600 + (-6944237660731541949400733893858881 : Int) * 1361541500614099802065142284288) * (4356932801965119366608455309721600 : Int) = (-9099177282256528973665857283858881 : Int) * 1361541500614099802065142284288 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) = N3.frac (-9099177282256528973665857283858881) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G033082F04.g.lo = N3.frac (739387922217) (274877906944) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G033082F04.g.hi = N3.frac (1478775844437) (549755813888) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G033082F04.l.lo = N3.frac (3272481958175) (2199023255552) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G033082F04.l.hi = N3.frac (3272481958177) (2199023255552) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G033082F04.a.lo = N3.frac (1637845038809) (1099511627776) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G033082F04.a.hi = N3.frac (1637845038811) (1099511627776) := by simp only [q11EdgeS005G033082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G033082FE.getD 4 dflt).g.lo = q11EdgeS005G033082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G033082FE.getD 4 dflt).g.lo = N3.frac (739387922217) (274877906944) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G033082FE.getD 4 dflt).g.hi = q11EdgeS005G033082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G033082FE.getD 4 dflt).g.hi = N3.frac (1478775844437) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G033082FE.getD 4 dflt).l.lo = q11EdgeS005G033082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G033082FE.getD 4 dflt).l.lo = N3.frac (3272481958175) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G033082FE.getD 4 dflt).l.hi = q11EdgeS005G033082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G033082FE.getD 4 dflt).l.hi = N3.frac (3272481958177) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G033082FE.getD 4 dflt).a.lo = q11EdgeS005G033082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G033082FE.getD 4 dflt).a.lo = N3.frac (1637845038809) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G033082FE.getD 4 dflt).a.hi = q11EdgeS005G033082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G033082FE.getD 4 dflt).a.hi = N3.frac (1637845038811) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-15889237735338600000 : Int) * (3272481958177 : Int) * (1361541500614099802065142284288 : Int) = (-812456934657511603127089565625 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) = N3.frac (-812456934657511603127089565625) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-15889237735338600000 : Int) * (3272481958175 : Int) * (1361541500614099802065142284288 : Int) = (-812456934657015064447860234375 : Int) * 39626072993679548441 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) = N3.frac (-812456934657015064447860234375) (1361541500614099802065142284288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-8616370715552616592989 : Int) * (1637845038811 : Int) * (8713865603930238733216910619443200 : Int) = (-14112280029024239165056671295496079 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi) = N3.frac (-14112280029024239165056671295496079) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-8616370715552616592989 : Int) * (1637845038809 : Int) * (8713865603930238733216910619443200 : Int) = (-14112280029007006423625566062310101 : Int) * 7925214598735909688200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo) = N3.frac (-14112280029007006423625566062310101) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-812456934657511603127089565625 : Int) * 8713865603930238733216910619443200 + (-14112280029024239165056671295496079 : Int) * 1361541500614099802065142284288) * (8713865603930238733216910619443200 : Int) = (-19312004410832313425070044515496079 : Int) * 1361541500614099802065142284288 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) = N3.frac (-19312004410832313425070044515496079) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (1361541500614099802065142284288 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-812456934657015064447860234375 : Int) * 8713865603930238733216910619443200 + (-14112280029007006423625566062310101 : Int) * 1361541500614099802065142284288) * (8713865603930238733216910619443200 : Int) = (-19312004410811902836091871562310101 : Int) * 1361541500614099802065142284288 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) = N3.frac (-19312004410811902836091871562310101) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G033082E0.g.lo = N3.frac (1493560021) (17179869184) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G033082E0.g.hi = N3.frac (47793920673) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G033082E0.l.lo = N3.frac (-547720049133) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G033082E0.l.hi = N3.frac (-1095440098265) (1099511627776) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G033082E0.a.lo = N3.frac (-128742474363) (549755813888) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G033082E0.a.hi = N3.frac (-64371237181) (274877906944) := by simp only [q11EdgeS005G033082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-15889237735338600000 : Int) * (-1095440098265 : Int) * (680770750307049901032571142144 : Int) = (271964189783675969485117640625 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) = N3.frac (271964189783675969485117640625) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-15889237735338600000 : Int) * (-547720049133 : Int) * (340385375153524950516285571072 : Int) = (135982094891962119412366153125 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) = N3.frac (135982094891962119412366153125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-8616370715552616592989 : Int) * (-64371237181 : Int) * (2178466400982559683304227654860800 : Int) = (554646442970260168192451060724009 : Int) * 7925214598735909688200 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi) = N3.frac (554646442970260168192451060724009) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-8616370715552616592989 : Int) * (-128742474363 : Int) * (4356932801965119366608455309721600 : Int) = (1109292885949136707100454738041007 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo) = N3.frac (1109292885949136707100454738041007) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((271964189783675969485117640625 : Int) * 2178466400982559683304227654860800 + (554646442970260168192451060724009 : Int) * 680770750307049901032571142144) * (2178466400982559683304227654860800 : Int) = (1424931850278023270544827510724009 : Int) * 680770750307049901032571142144 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) = N3.frac (1424931850278023270544827510724009) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((135982094891962119412366153125 : Int) * 4356932801965119366608455309721600 + (1109292885949136707100454738041007 : Int) * 340385375153524950516285571072) * (4356932801965119366608455309721600 : Int) = (2849863700566251835578741498041007 : Int) * 340385375153524950516285571072 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) = N3.frac (2849863700566251835578741498041007) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G033082E2.g.lo = N3.frac (21004928193) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G033082E2.g.hi = N3.frac (21004928197) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G033082E2.l.lo = N3.frac (824312205793) (1099511627776) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G033082E2.l.hi = N3.frac (412156102897) (549755813888) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G033082E2.a.lo = N3.frac (-96225377811) (68719476736) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G033082E2.a.hi = N3.frac (-769803022487) (549755813888) := by simp only [q11EdgeS005G033082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-15889237735338600000 : Int) * (412156102897 : Int) * (340385375153524950516285571072 : Int) = (-102325723484392363667748815625 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) = N3.frac (-102325723484392363667748815625) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-15889237735338600000 : Int) * (824312205793 : Int) * (680770750307049901032571142144 : Int) = (-204651446968536457995882965625 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) = N3.frac (-204651446968536457995882965625) (680770750307049901032571142144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-8616370715552616592989 : Int) * (-769803022487 : Int) * (4356932801965119366608455309721600 : Int) = (6632908219700879191764400493543643 : Int) * 7925214598735909688200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi) = N3.frac (6632908219700879191764400493543643) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-8616370715552616592989 : Int) * (-96225377811 : Int) * (544616600245639920826056913715200 : Int) = (829113527463686945309994138767079 : Int) * 7925214598735909688200 * 68719476736 := by decide +kernel
  have hBridge758 : (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo) = N3.frac (829113527463686945309994138767079) (544616600245639920826056913715200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-102325723484392363667748815625 : Int) * 4356932801965119366608455309721600 + (6632908219700879191764400493543643 : Int) * 340385375153524950516285571072) * (4356932801965119366608455309721600 : Int) = (5323138959100656936817215653543643 : Int) * 340385375153524950516285571072 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)) = N3.frac (5323138959100656936817215653543643) (4356932801965119366608455309721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (680770750307049901032571142144 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-204651446968536457995882965625 : Int) * 544616600245639920826056913715200 + (829113527463686945309994138767079 : Int) * 680770750307049901032571142144) * (544616600245639920826056913715200 : Int) = (665392369888857778913287766267079 : Int) * 680770750307049901032571142144 * 544616600245639920826056913715200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)) = N3.frac (665392369888857778913287766267079) (544616600245639920826056913715200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((1920333604135580411580494243200371 : Int) * 4356932801965119366608455309721600 - (5243134418587585531596706605817833 : Int) * 1742773120786047746643382123888640) * (8713865603930238733216910619443200 : Int) = (-884600816497269005290941995633811 : Int) * 1742773120786047746643382123888640 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))) = N3.frac (-884600816497269005290941995633811) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((9601668020698312646880644169187833 : Int) * 1089233200491279841652113827430400 - (1310783604294980444571147564806211 : Int) * 8713865603930238733216910619443200) * (1742773120786047746643382123888640 : Int) = (-176920162732306181937707269852371 : Int) * 8713865603930238733216910619443200 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))) = N3.frac (-176920162732306181937707269852371) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-884600816497269005290941995633811 : Int) * (272308300122819960413028456857600000000000000 : Int) = (-2064068571826961012345531323145559 : Int) * 93750000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)))) = N3.frac (-2064068571826961012345531323145559) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-176920162732306181937707269852371 : Int) * (54461660024563992082605691371520000000000000 : Int) = (-412813713042047757854650296322199 : Int) * 93750000000 * 1742773120786047746643382123888640 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)))) = N3.frac (-412813713042047757854650296322199) (54461660024563992082605691371520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 272308300122819960413028456857600000000000000 + (-2064068571826961012345531323145559 : Int) * 1) * (272308300122819960413028456857600000000000000 : Int) = (-2064068571826961012345531323145559 : Int) * 1 * 272308300122819960413028456857600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) = N3.frac (-2064068571826961012345531323145559) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 54461660024563992082605691371520000000000000 + (-412813713042047757854650296322199 : Int) * 1) * (54461660024563992082605691371520000000000000 : Int) = (-412813713042047757854650296322199 : Int) * 1 * 54461660024563992082605691371520000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) = N3.frac (-412813713042047757854650296322199) (54461660024563992082605691371520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((1310783604294980444571147564806211 : Int) * 1742773120786047746643382123888640 - (2196283711861102693851764711706567 : Int) * 1089233200491279841652113827430400) * (8713865603930238733216910619443200 : Int) = (-495149724945669912689643040083147 : Int) * 1089233200491279841652113827430400 * 1742773120786047746643382123888640 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))) = N3.frac (-495149724945669912689643040083147) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((5243134418587585531596706605817833 : Int) * 8713865603930238733216910619443200 - (10981418559285102880280650605346857 : Int) * 4356932801965119366608455309721600) * (8713865603930238733216910619443200 : Int) = (-495149722109931817087237393711191 : Int) * 4356932801965119366608455309721600 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))) = N3.frac (-495149722109931817087237393711191) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-495149724945669912689643040083147 : Int) * (1 : Int) = (0 : Int) * 1 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-495149722109931817087237393711191 : Int) * (1 : Int) = (0 : Int) * 1 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-2064068571826961012345531323145559 : Int) * 1 + (0 : Int) * 272308300122819960413028456857600000000000000) * (272308300122819960413028456857600000000000000 : Int) = (-2064068571826961012345531323145559 : Int) * 272308300122819960413028456857600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) = N3.frac (-2064068571826961012345531323145559) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-412813713042047757854650296322199 : Int) * 1 + (0 : Int) * 54461660024563992082605691371520000000000000) * (54461660024563992082605691371520000000000000 : Int) = (-412813713042047757854650296322199 : Int) * 54461660024563992082605691371520000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) = N3.frac (-412813713042047757854650296322199) (54461660024563992082605691371520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((10981418559285102880280650605346857 : Int) * 8713865603930238733216910619443200 - (11244153353021032475990497376875821 : Int) * 8713865603930238733216910619443200) * (2178466400982559683304227654860800 : Int) = (-65683698433982398927461692882241 : Int) * 8713865603930238733216910619443200 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))) = N3.frac (-65683698433982398927461692882241) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((2196283711861102693851764711706567 : Int) * 8713865603930238733216910619443200 - (11244153352994266191918188983689843 : Int) * 1742773120786047746643382123888640) * (544616600245639920826056913715200 : Int) = (-16420924605547045166210339072313 : Int) * 1742773120786047746643382123888640 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))) = N3.frac (-16420924605547045166210339072313) (544616600245639920826056913715200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (10892332004912798416521138274304000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-65683698433982398927461692882241 : Int) * (10892332004912798416521138274304000000000000 : Int) = (-94324117314535293503779404174649348250991 : Int) * 15000000000 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)))) = N3.frac (-94324117314535293503779404174649348250991) (10892332004912798416521138274304000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (2723083001228199604130284568576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-16420924605547045166210339072313 : Int) * (2723083001228199604130284568576000000000000 : Int) = (-23581029324399594588741395356893951491063 : Int) * 15000000000 * 544616600245639920826056913715200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)))) = N3.frac (-23581029324399594588741395356893951491063) (2723083001228199604130284568576000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (10892332004912798416521138274304000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-2064068571826961012345531323145559 : Int) * 10892332004912798416521138274304000000000000 + (-94324117314535293503779404174649348250991 : Int) * 272308300122819960413028456857600000000000000) * (136154150061409980206514228428800000000000000 : Int) = (-1179051467463725454710723058355882514710167 : Int) * 272308300122819960413028456857600000000000000 * 10892332004912798416521138274304000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) = N3.frac (-1179051467463725454710723058355882514710167) (136154150061409980206514228428800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (2723083001228199604130284568576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-412813713042047757854650296322199 : Int) * 2723083001228199604130284568576000000000000 + (-23581029324399594588741395356893951491063 : Int) * 54461660024563992082605691371520000000000000) * (54461660024563992082605691371520000000000000 : Int) = (-471620586900805604816875664992529326143459 : Int) * 54461660024563992082605691371520000000000000 * 2723083001228199604130284568576000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) = N3.frac (-471620586900805604816875664992529326143459) (54461660024563992082605691371520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((11244153352994266191918188983689843 : Int) * 4356932801965119366608455309721600 - (5683449968598932968865467517564877 : Int) * 8713865603930238733216910619443200) * (8713865603930238733216910619443200 : Int) = (-122746584203599745812746051439911 : Int) * 8713865603930238733216910619443200 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))) = N3.frac (-122746584203599745812746051439911) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((11244153353021032475990497376875821 : Int) * 272308300122819960413028456857600 - (355215623036795479648523815060743 : Int) * 8713865603930238733216910619443200) * (1742773120786047746643382123888640 : Int) = (-24549316831284574552452941013591 : Int) * 8713865603930238733216910619443200 * 272308300122819960413028456857600 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))) = N3.frac (-24549316831284574552452941013591) (1742773120786047746643382123888640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-122746584203599745812746051439911 : Int) * (1089233200491279841652113827430400000000000000 : Int) = (-8467023967161318041604686527279098862928973 : Int) * 375000000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)))) = N3.frac (-8467023967161318041604686527279098862928973) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-24549316831284574552452941013591 : Int) * (217846640098255968330422765486080000000000000 : Int) = (-1693404792781414189730863042451069855461213 : Int) * 375000000000 * 1742773120786047746643382123888640 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)))) = N3.frac (-1693404792781414189730863042451069855461213) (217846640098255968330422765486080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1179051467463725454710723058355882514710167 : Int) * 1089233200491279841652113827430400000000000000 + (-8467023967161318041604686527279098862928973 : Int) * 136154150061409980206514228428800000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-17899435706871121679290470994126158980610309 : Int) * 136154150061409980206514228428800000000000000 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) = N3.frac (-17899435706871121679290470994126158980610309) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (54461660024563992082605691371520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-471620586900805604816875664992529326143459 : Int) * 217846640098255968330422765486080000000000000 + (-1693404792781414189730863042451069855461213 : Int) * 54461660024563992082605691371520000000000000) * (217846640098255968330422765486080000000000000 : Int) = (-3579887140384636608998365702421187160035049 : Int) * 54461660024563992082605691371520000000000000 * 217846640098255968330422765486080000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) = N3.frac (-3579887140384636608998365702421187160035049) (217846640098255968330422765486080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (348554624157209549328676424777728 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((355215623036795479648523815060743 : Int) * 348554624157209549328676424777728 - (456140158883580117728585508669765 : Int) * 272308300122819960413028456857600) * (8713865603930238733216910619443200 : Int) = (-36604034912047594461875634800349 : Int) * 272308300122819960413028456857600 * 348554624157209549328676424777728 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))) = N3.frac (-36604034912047594461875634800349) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((5683449968598932968865467517564877 : Int) * 8713865603930238733216910619443200 - (11403503972069092354236464763558147 : Int) * 4356932801965119366608455309721600) * (8713865603930238733216910619443200 : Int) = (-36604034871226416505529728428393 : Int) * 4356932801965119366608455309721600 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))) = N3.frac (-36604034871226416505529728428393) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (21784664009825596833042276548608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-36604034912047594461875634800349 : Int) * (21784664009825596833042276548608000000000000 : Int) = (-63655439636209073880594029007005163286371 : Int) * 7500000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)))) = N3.frac (-63655439636209073880594029007005163286371) (21784664009825596833042276548608000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (21784664009825596833042276548608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-36604034871226416505529728428393 : Int) * (21784664009825596833042276548608000000000000 : Int) = (-63655439565219904639476389102256177394647 : Int) * 7500000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)))) = N3.frac (-63655439565219904639476389102256177394647) (21784664009825596833042276548608000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (21784664009825596833042276548608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-17899435706871121679290470994126158980610309 : Int) * 21784664009825596833042276548608000000000000 + (-63655439636209073880594029007005163286371 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-21082207688681575373320172444476417144928859 : Int) * 1089233200491279841652113827430400000000000000 * 21784664009825596833042276548608000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) = N3.frac (-21082207688681575373320172444476417144928859) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (21784664009825596833042276548608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-3579887140384636608998365702421187160035049 : Int) * 21784664009825596833042276548608000000000000 + (-63655439565219904639476389102256177394647 : Int) * 217846640098255968330422765486080000000000000) * (217846640098255968330422765486080000000000000 : Int) = (-4216441536036835655393129593443748933981519 : Int) * 217846640098255968330422765486080000000000000 * 21784664009825596833042276548608000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) = N3.frac (-4216441536036835655393129593443748933981519) (217846640098255968330422765486080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((11403503972069092354236464763558147 : Int) * 2178466400982559683304227654860800 - (2846491994639542778451207719794071 : Int) * 8713865603930238733216910619443200) * (8713865603930238733216910619443200 : Int) = (17535993510921240431633884381863 : Int) * 8713865603930238733216910619443200 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))) = N3.frac (17535993510921240431633884381863) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (348554624157209549328676424777728 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (670297354148479902555146970726400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((456140158883580117728585508669765 : Int) * 4356932801965119366608455309721600 - (5692983989253785486564757292995153 : Int) * 348554624157209549328676424777728) * (670297354148479902555146970726400 : Int) = (1348922583225536160394086981063 : Int) * 348554624157209549328676424777728 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))) = N3.frac (1348922583225536160394086981063) (670297354148479902555146970726400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (17535993510921240431633884381863 : Int) * (272308300122819960413028456857600000000000000 : Int) = (470050561410094779386042807744558524910751 : Int) * 93750000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)))) = N3.frac (470050561410094779386042807744558524910751) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (670297354148479902555146970726400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (20946792317139996954848342835200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (1348922583225536160394086981063 : Int) * (20946792317139996954848342835200000000000000 : Int) = (36157735639502332531846082639811331369151 : Int) * 93750000000 * 670297354148479902555146970726400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)))) = N3.frac (36157735639502332531846082639811331369151) (20946792317139996954848342835200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-21082207688681575373320172444476417144928859 : Int) * 272308300122819960413028456857600000000000000 + (470050561410094779386042807744558524910751 : Int) * 1089233200491279841652113827430400000000000000) * (217846640098255968330422765486080000000000000 : Int) = (-3840401088608239251155200242699636609057171 : Int) * 1089233200491279841652113827430400000000000000 * 272308300122819960413028456857600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) = N3.frac (-3840401088608239251155200242699636609057171) (217846640098255968330422765486080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (20946792317139996954848342835200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-4216441536036835655393129593443748933981519 : Int) * 20946792317139996954848342835200000000000000 + (36157735639502332531846082639811331369151 : Int) * 217846640098255968330422765486080000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-19202005426930056985309651669948555438711743 : Int) * 217846640098255968330422765486080000000000000 * 20946792317139996954848342835200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) = N3.frac (-19202005426930056985309651669948555438711743) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((5692983989253785486564757292995153 : Int) * 8713865603930238733216910619443200 - (11333855271493571681620947488308629 : Int) * 4356932801965119366608455309721600) * (8713865603930238733216910619443200 : Int) = (52112707013999291508567097681677 : Int) * 4356932801965119366608455309721600 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))) = N3.frac (52112707013999291508567097681677) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((2846491994639542778451207719794071 : Int) * 8713865603930238733216910619443200 - (11333855271469983245095706815122651 : Int) * 2178466400982559683304227654860800) * (8713865603930238733216910619443200 : Int) = (52112707088187868709124064053633 : Int) * 2178466400982559683304227654860800 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))) = N3.frac (52112707088187868709124064053633) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (52112707013999291508567097681677 : Int) * (272308300122819960413028456857600000000000000 : Int) = (1628522094170106957304722038716217217439441 : Int) * 93750000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)))) = N3.frac (1628522094170106957304722038716217217439441) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (52112707088187868709124064053633 : Int) * (272308300122819960413028456857600000000000000 : Int) = (1628522096488499994797397712106323228648789 : Int) * 93750000000 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)))) = N3.frac (1628522096488499994797397712106323228648789) (272308300122819960413028456857600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-3840401088608239251155200242699636609057171 : Int) * 272308300122819960413028456857600000000000000 + (1628522094170106957304722038716217217439441 : Int) * 217846640098255968330422765486080000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-12687917066360768426557113058633314175528091 : Int) * 217846640098255968330422765486080000000000000 * 272308300122819960413028456857600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) = N3.frac (-12687917066360768426557113058633314175528091) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (272308300122819960413028456857600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-19202005426930056985309651669948555438711743 : Int) * 272308300122819960413028456857600000000000000 + (1628522096488499994797397712106323228648789 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-12687917040976057006120060821523262524116587 : Int) * 1089233200491279841652113827430400000000000000 * 272308300122819960413028456857600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) = N3.frac (-12687917040976057006120060821523262524116587) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (34038537515352495051628557107200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((11333855271469983245095706815122651 : Int) * 8713865603930238733216910619443200 - (11259468453054270146738574483096027 : Int) * 8713865603930238733216910619443200) * (34038537515352495051628557107200 : Int) = (290573509436379290457548171979 : Int) * 8713865603930238733216910619443200 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) = N3.frac (290573509436379290457548171979) (34038537515352495051628557107200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((11333855271493571681620947488308629 : Int) * 8713865603930238733216910619443200 - (11259468453033859557760401529910049 : Int) * 8713865603930238733216910619443200) * (435693280196511936660845530972160 : Int) = (3719340922985606193027297919929 : Int) * 8713865603930238733216910619443200 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) = N3.frac (3719340922985606193027297919929) (435693280196511936660845530972160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (34038537515352495051628557107200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (1063704297354765470363392409600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (290573509436379290457548171979 : Int) * (1063704297354765470363392409600000000000000 : Int) = (9080422169789994990319587277524567276007 : Int) * 93750000000 * 34038537515352495051628557107200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo)))) = N3.frac (9080422169789994990319587277524567276007) (1063704297354765470363392409600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (13615415006140998020651422842880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (3719340922985606193027297919929 : Int) * (13615415006140998020651422842880000000000000 : Int) = (116229403842060413224441191266772150693357 : Int) * 93750000000 * 435693280196511936660845530972160 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi)))) = N3.frac (116229403842060413224441191266772150693357) (13615415006140998020651422842880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (1063704297354765470363392409600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-12687917066360768426557113058633314175528091 : Int) * 1063704297354765470363392409600000000000000 + (9080422169789994990319587277524567276007 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-3389564764495813556469855686448157284896923 : Int) * 1089233200491279841652113827430400000000000000 * 1063704297354765470363392409600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))))) = N3.frac (-3389564764495813556469855686448157284896923) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (13615415006140998020651422842880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-12687917040976057006120060821523262524116587 : Int) * 13615415006140998020651422842880000000000000 + (116229403842060413224441191266772150693357 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-3389564733611223948164765520181490468648027 : Int) * 1089233200491279841652113827430400000000000000 * 13615415006140998020651422842880000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))))) = N3.frac (-3389564733611223948164765520181490468648027) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (136154150061409980206514228428800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-3461436133667453403035962995067743 : Int) * 136154150061409980206514228428800 - (-93992674424973628051018040654841 : Int) * 2178466400982559683304227654860800) * (2178466400982559683304227654860800 : Int) = (-1957553342867875354219674344590287 : Int) * 2178466400982559683304227654860800 * 136154150061409980206514228428800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))) = N3.frac (-1957553342867875354219674344590287) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-6922872267324701511582839513542497 : Int) * 4356932801965119366608455309721600 - (-3007765581609361392121663777547901 : Int) * 4356932801965119366608455309721600) * (1089233200491279841652113827430400 : Int) = (-978776671428835029865293933998649 : Int) * 4356932801965119366608455309721600 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))) = N3.frac (-978776671428835029865293933998649) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-1957553342867875354219674344590287 : Int) * (136154150061409980206514228428800000000000000 : Int) = (-95208308770133840256625819962331611698032339 : Int) * 187500000000 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)))) = N3.frac (-95208308770133840256625819962331611698032339) (136154150061409980206514228428800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (68077075030704990103257114214400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-978776671428835029865293933998649 : Int) * (68077075030704990103257114214400000000000000 : Int) = (-47604154384818745836575954126802379514930453 : Int) * 187500000000 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)))) = N3.frac (-47604154384818745836575954126802379514930453) (68077075030704990103257114214400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 136154150061409980206514228428800000000000000 + (-95208308770133840256625819962331611698032339 : Int) * 1) * (136154150061409980206514228428800000000000000 : Int) = (-95208308770133840256625819962331611698032339 : Int) * 1 * 136154150061409980206514228428800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) = N3.frac (-95208308770133840256625819962331611698032339) (136154150061409980206514228428800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (68077075030704990103257114214400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (68077075030704990103257114214400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 68077075030704990103257114214400000000000000 + (-47604154384818745836575954126802379514930453 : Int) * 1) * (68077075030704990103257114214400000000000000 : Int) = (-47604154384818745836575954126802379514930453 : Int) * 1 * 68077075030704990103257114214400000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) = N3.frac (-47604154384818745836575954126802379514930453) (68077075030704990103257114214400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-8300143163529754501299214666977453 : Int) * 4356932801965119366608455309721600 - (-6922872267324701511582839513542497 : Int) * 4356932801965119366608455309721600) * (1089233200491279841652113827430400 : Int) = (-344317724051263247429093788358739 : Int) * 4356932801965119366608455309721600 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))) = N3.frac (-344317724051263247429093788358739) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-518758947716843631746488225024029 : Int) * 2178466400982559683304227654860800 - (-3461436133667453403035962995067743 : Int) * 272308300122819960413028456857600) * (2178466400982559683304227654860800 : Int) = (-688635448067295650935942805124489 : Int) * 272308300122819960413028456857600 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))) = N3.frac (-688635448067295650935942805124489) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (108923320049127984165211382743040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-344317724051263247429093788358739 : Int) * (108923320049127984165211382743040000000000000 : Int) = (-7484074851908690898042795479375430678713453 : Int) * 300000000000 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)))) = N3.frac (-7484074851908690898042795479375430678713453) (108923320049127984165211382743040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-688635448067295650935942805124489 : Int) * (217846640098255968330422765486080000000000000 : Int) = (-14968149703051605727669385716649122310763703 : Int) * 300000000000 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)))) = N3.frac (-14968149703051605727669385716649122310763703) (217846640098255968330422765486080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (136154150061409980206514228428800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (108923320049127984165211382743040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (41893584634279993909696685670400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-95208308770133840256625819962331611698032339 : Int) * 108923320049127984165211382743040000000000000 + (-7484074851908690898042795479375430678713453 : Int) * 136154150061409980206514228428800000000000000) * (41893584634279993909696685670400000000000000 : Int) = (-32173354564621447347439789018938738475822817 : Int) * 136154150061409980206514228428800000000000000 * 108923320049127984165211382743040000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) = N3.frac (-32173354564621447347439789018938738475822817) (41893584634279993909696685670400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (68077075030704990103257114214400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (217846640098255968330422765486080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-47604154384818745836575954126802379514930453 : Int) * 217846640098255968330422765486080000000000000 + (-14968149703051605727669385716649122310763703 : Int) * 68077075030704990103257114214400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-836507218672357962023562194612083683792705763 : Int) * 68077075030704990103257114214400000000000000 * 217846640098255968330422765486080000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) = N3.frac (-836507218672357962023562194612083683792705763) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (272308300122819960413028456857600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-909917728234776938060517062045187 : Int) * 272308300122819960413028456857600 - (-518758947716843631746488225024029 : Int) * 435693280196511936660845530972160) * (2178466400982559683304227654860800 : Int) = (-399517059439135636330679510033703 : Int) * 435693280196511936660845530972160 * 272308300122819960413028456857600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))) = N3.frac (-399517059439135636330679510033703) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-9099177282256528973665857283858881 : Int) * 4356932801965119366608455309721600 - (-8300143163529754501299214666977453 : Int) * 4356932801965119366608455309721600) * (1089233200491279841652113827430400 : Int) = (-199758529681693618091660654220357 : Int) * 4356932801965119366608455309721600 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))) = N3.frac (-199758529681693618091660654220357) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-399517059439135636330679510033703 : Int) * (1089233200491279841652113827430400000000000000 : Int) = (-890594874841961509175241287588141395985067 : Int) * 500000000000 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)))) = N3.frac (-890594874841961509175241287588141395985067) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-199758529681693618091660654220357 : Int) * (544616600245639920826056913715200000000000000 : Int) = (-445297437336552398707872969841752312336273 : Int) * 500000000000 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)))) = N3.frac (-445297437336552398707872969841752312336273) (544616600245639920826056913715200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (41893584634279993909696685670400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-32173354564621447347439789018938738475822817 : Int) * 1089233200491279841652113827430400000000000000 + (-890594874841961509175241287588141395985067 : Int) * 41893584634279993909696685670400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-837397813554999592542609755779995341767378309 : Int) * 41893584634279993909696685670400000000000000 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))))) = N3.frac (-837397813554999592542609755779995341767378309) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-836507218672357962023562194612083683792705763 : Int) * 544616600245639920826056913715200000000000000 + (-445297437336552398707872969841752312336273 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-837397813547031066820977940551767188417378309 : Int) * 1089233200491279841652113827430400000000000000 * 544616600245639920826056913715200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))))) = N3.frac (-837397813547031066820977940551767188417378309) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (670297354148479902555146970726400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-19312004410832313425070044515496079 : Int) * 4356932801965119366608455309721600 - (-9099177282256528973665857283858881 : Int) * 8713865603930238733216910619443200) * (670297354148479902555146970726400 : Int) = (-85665372793788882902948457521409 : Int) * 8713865603930238733216910619443200 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo))) = N3.frac (-85665372793788882902948457521409) (670297354148479902555146970726400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-19312004410811902836091871562310101 : Int) * 435693280196511936660845530972160 - (-909917728234776938060517062045187 : Int) * 8713865603930238733216910619443200) * (8713865603930238733216910619443200 : Int) = (-1113649846116364074881530321406361 : Int) * 8713865603930238733216910619443200 * 435693280196511936660845530972160 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi))) = N3.frac (-1113649846116364074881530321406361) (8713865603930238733216910619443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (670297354148479902555146970726400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-85665372793788882902948457521409 : Int) * (1 : Int) = (0 : Int) * 1 * 670297354148479902555146970726400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-1113649846116364074881530321406361 : Int) * (1 : Int) = (0 : Int) * 1 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-837397813554999592542609755779995341767378309 : Int) * 1 + (0 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-837397813554999592542609755779995341767378309 : Int) * 1089233200491279841652113827430400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo))))) = N3.frac (-837397813554999592542609755779995341767378309) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-837397813547031066820977940551767188417378309 : Int) * 1 + (0 : Int) * 1089233200491279841652113827430400000000000000) * (1089233200491279841652113827430400000000000000 : Int) = (-837397813547031066820977940551767188417378309 : Int) * 1089233200491279841652113827430400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi))))) = N3.frac (-837397813547031066820977940551767188417378309) (1089233200491279841652113827430400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (1742773120786047746643382123888640 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((1920333604135580411580494243200371 : Int) * 8713865603930238733216910619443200 - (11259468453054270146738574483096027 : Int) * 1742773120786047746643382123888640) * (2178466400982559683304227654860800 : Int) = (-414450108094092022209025816773543 : Int) * 1742773120786047746643382123888640 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) = N3.frac (-414450108094092022209025816773543) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (8713865603930238733216910619443200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((9601668020698312646880644169187833 : Int) * 8713865603930238733216910619443200 - (11259468453033859557760401529910049 : Int) * 8713865603930238733216910619443200) * (1089233200491279841652113827430400 : Int) = (-207225054041943363859969670090277 : Int) * 8713865603930238733216910619443200 * 8713865603930238733216910619443200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) = N3.frac (-207225054041943363859969670090277) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (544616600245639920826056913715200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((1424931850278023270544827510724009 : Int) * 544616600245639920826056913715200 - (665392369888857778913287766267079 : Int) * 2178466400982559683304227654860800) * (2178466400982559683304227654860800 : Int) = (-1236637629277407845108323554344307 : Int) * 2178466400982559683304227654860800 * 544616600245639920826056913715200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo))) = N3.frac (-1236637629277407845108323554344307) (2178466400982559683304227654860800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((2849863700566251835578741498041007 : Int) * 4356932801965119366608455309721600 - (5323138959100656936817215653543643 : Int) * 4356932801965119366608455309721600) * (1089233200491279841652113827430400 : Int) = (-618318814633601275309618538875659 : Int) * 4356932801965119366608455309721600 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi))) = N3.frac (-618318814633601275309618538875659) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (43569328019651193666084553097216 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-414450108094092022209025816773543 : Int) * 2178466400982559683304227654860800 + (-1236637629277407845108323554344307 : Int) * 2178466400982559683304227654860800) * (43569328019651193666084553097216 : Int) = (-33021754747429997346346987422357 : Int) * 2178466400982559683304227654860800 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) = N3.frac (-33021754747429997346346987422357) (43569328019651193666084553097216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (68077075030704990103257114214400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-207225054041943363859969670090277 : Int) * 1089233200491279841652113827430400 + (-618318814633601275309618538875659 : Int) * 1089233200491279841652113827430400) * (68077075030704990103257114214400 : Int) = (-51596491792221539948099263060371 : Int) * 1089233200491279841652113827430400 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) = N3.frac (-51596491792221539948099263060371) (68077075030704990103257114214400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (12984671598568914433146880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-15889237735338600000 : Int) * (157148464642155793327314923 : Int) * (12984671598568914433146880000000000000000 : Int) = (-12484846572213327866065337161904241189639 : Int) * 39626072993679548441 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-12484846572213327866065337161904241189639) (12984671598568914433146880000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (103877372788551315465175040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-15889237735338600000 : Int) * (1257187716482548928405104471 : Int) * (103877372788551315465175040000000000000000 : Int) = (-99878772525693408314995951971941907794403 : Int) * 39626072993679548441 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-99878772525693408314995951971941907794403) (103877372788551315465175040000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (4356932801965119366608455309721600 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-3007765581609361392121663777547901 : Int) * 4356932801965119366608455309721600 - (2849863700566251835578741498041007 : Int) * 4356932801965119366608455309721600) * (1089233200491279841652113827430400 : Int) = (-1464407320543903306925101318897227 : Int) * 4356932801965119366608455309721600 * 4356932801965119366608455309721600 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo))) = N3.frac (-1464407320543903306925101318897227) (1089233200491279841652113827430400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (136154150061409980206514228428800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (2178466400982559683304227654860800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-93992674424973628051018040654841 : Int) * 2178466400982559683304227654860800 - (1424931850278023270544827510724009 : Int) * 136154150061409980206514228428800) * (435693280196511936660845530972160 : Int) = (-585762928215520263872223232240293 : Int) * 136154150061409980206514228428800 * 2178466400982559683304227654860800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi))) = N3.frac (-585762928215520263872223232240293) (435693280196511936660845530972160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (12984671598568914433146880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (1089233200491279841652113827430400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-12484846572213327866065337161904241189639 : Int) * 1089233200491279841652113827430400 + (-1464407320543903306925101318897227 : Int) * 12984671598568914433146880000000000000000) * (6648151858467284189771202560000000000000000 : Int) = (-15330274407277321199731979231492304252767043 : Int) * 12984671598568914433146880000000000000000 * 1089233200491279841652113827430400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) = N3.frac (-15330274407277321199731979231492304252767043) (6648151858467284189771202560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (103877372788551315465175040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (435693280196511936660845530972160 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-99878772525693408314995951971941907794403 : Int) * 435693280196511936660845530972160 + (-585762928215520263872223232240293 : Int) * 103877372788551315465175040000000000000000) * (13296303716934568379542405120000000000000000 : Int) = (-30660548807834662754560669359741724598074209 : Int) * 103877372788551315465175040000000000000000 * 435693280196511936660845530972160 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) = N3.frac (-30660548807834662754560669359741724598074209) (13296303716934568379542405120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-15330274407277321199731979231492304252767043 : Int) * 1 + (0 : Int) * 6648151858467284189771202560000000000000000) * (6648151858467284189771202560000000000000000 : Int) = (-15330274407277321199731979231492304252767043 : Int) * 6648151858467284189771202560000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat)) = N3.frac (-15330274407277321199731979231492304252767043) (6648151858467284189771202560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-30660548807834662754560669359741724598074209 : Int) * 1 + (0 : Int) * 13296303716934568379542405120000000000000000) * (13296303716934568379542405120000000000000000 : Int) = (-30660548807834662754560669359741724598074209 : Int) * 13296303716934568379542405120000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat)) = N3.frac (-30660548807834662754560669359741724598074209) (13296303716934568379542405120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (43569328019651193666084553097216 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-33021754747429997346346987422357 : Int) * 13296303716934568379542405120000000000000000 - (-30660548807834662754560669359741724598074209 : Int) * 43569328019651193666084553097216) * (13296303716934568379542405120000000000000000 : Int) = (20583109004541816884703800639540003406667959 : Int) * 43569328019651193666084553097216 * 13296303716934568379542405120000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat))) = N3.frac (20583109004541816884703800639540003406667959) (13296303716934568379542405120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (68077075030704990103257114214400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-51596491792221539948099263060371 : Int) * 6648151858467284189771202560000000000000000 - (-15330274407277321199731979231492304252767043 : Int) * 68077075030704990103257114214400) * (6648151858467284189771202560000000000000000 : Int) = (10291554505693186439175410573252948784017043 : Int) * 68077075030704990103257114214400 * 6648151858467284189771202560000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat))) = N3.frac (10291554505693186439175410573252948784017043) (6648151858467284189771202560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-3389564764495813556469855686448157284896923 : Int) * (544616600245639920826056913715200000000000000 : Int) = (-3389564764495813556469855686448157284896923 : Int) * 1 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo)))))) = N3.frac (-3389564764495813556469855686448157284896923) (544616600245639920826056913715200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-3389564733611223948164765520181490468648027 : Int) * (544616600245639920826056913715200000000000000 : Int) = (-3389564733611223948164765520181490468648027 : Int) * 1 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi)))))) = N3.frac (-3389564733611223948164765520181490468648027) (544616600245639920826056913715200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (13296303716934568379542405120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (13615415006140998020651422842880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((20583109004541816884703800639540003406667959 : Int) * 544616600245639920826056913715200000000000000 - (-3389564733611223948164765520181490468648027 : Int) * 13296303716934568379542405120000000000000000) * (13615415006140998020651422842880000000000000000 : Int) = (21161842738991101088640810992893500750144190691 : Int) * 13296303716934568379542405120000000000000000 * 544616600245639920826056913715200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))))))) = N3.frac (21161842738991101088640810992893500750144190691) (13615415006140998020651422842880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (6648151858467284189771202560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (544616600245639920826056913715200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (13615415006140998020651422842880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((10291554505693186439175410573252948784017043 : Int) * 544616600245639920826056913715200000000000000 - (-3389564764495813556469855686448157284896923 : Int) * 6648151858467284189771202560000000000000000) * (13615415006140998020651422842880000000000000000 : Int) = (21161842746772041166342987246183243041789327139 : Int) * 6648151858467284189771202560000000000000000 * 544616600245639920826056913715200000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))))))) = N3.frac (21161842746772041166342987246183243041789327139) (13615415006140998020651422842880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (13615415006140998020651422842880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((21161842738991101088640810992893500750144190691 : Int) * 1089233200491279841652113827430400000000000000 - (-837397813547031066820977940551767188417378309 : Int) * 13615415006140998020651422842880000000000000000) * (27230830012281996041302845685760000000000000000 : Int) = (63258630816657978847806070499581181210722839107 : Int) * 13615415006140998020651422842880000000000000000 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)))))) = N3.frac (63258630816657978847806070499581181210722839107) (27230830012281996041302845685760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (13615415006140998020651422842880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (1089233200491279841652113827430400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((21161842746772041166342987246183243041789327139 : Int) * 1089233200491279841652113827430400000000000000 - (-837397813554999592542609755779995341767378309 : Int) * 13615415006140998020651422842880000000000000000) * (27230830012281996041302845685760000000000000000 : Int) = (63258630832419072146251218386866369627763112003 : Int) * 13615415006140998020651422842880000000000000000 * 1089233200491279841652113827430400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)))))) = N3.frac (63258630832419072146251218386866369627763112003) (27230830012281996041302845685760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (1525097373 : Int) * (17179869184 : Int) = (1525097373 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G033082FS48.d.lo) = N3.frac (1525097373) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (48803116821 : Int) * (549755813888 : Int) = (48803116821 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G033082FS48.d.hi) = N3.frac (48803116821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((63258630816657978847806070499581181210722839107 : Int) * 549755813888 - (48803116821 : Int) * 27230830012281996041302845685760000000000000000) * (27230830012281996041302845685760000000000000000 : Int) = (60841285979822958601300256217004931210722839107 : Int) * 27230830012281996041302845685760000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G033082FS48.d.hi)) = N3.frac (60841285979822958601300256217004931210722839107) (27230830012281996041302845685760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((63258630832419072146251218386866369627763112003 : Int) * 17179869184 - (1525097373 : Int) * 27230830012281996041302845685760000000000000000) * (27230830012281996041302845685760000000000000000 : Int) = (60841286039420395149003404567146369627763112003 : Int) * 27230830012281996041302845685760000000000000000 * 17179869184 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G033082FS48.d.lo)) = N3.frac (60841286039420395149003404567146369627763112003) (27230830012281996041302845685760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G033082D.lo = N3.frac (60841285979822958601300256217004931210722839107) (27230830012281996041302845685760000000000000000) := by simp only [q11EdgeS005G033082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G033082D.hi = N3.frac (60841286039420395149003404567146369627763112003) (27230830012281996041302845685760000000000000000) := by simp only [q11EdgeS005G033082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (60841285979822958601300256217004931210722839107 : Int) * 27230830012281996041302845685760000000000000000 = (60841285979822958601300256217004931210722839107 : Int) * 27230830012281996041302845685760000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.lo)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G033082FS48.d.hi)) = q11EdgeS005G033082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (27230830012281996041302845685760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (60841286039420395149003404567146369627763112003 : Int) * 27230830012281996041302845685760000000000000000 = (60841286039420395149003404567146369627763112003 : Int) * 27230830012281996041302845685760000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E2.l.hi) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E2.a.hi)))) - (((q11EdgeS005G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * q11EdgeS005G033082E0.l.lo) + (q11EdgeS005G033082Yp * q11EdgeS005G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 0 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 5 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 6 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 7 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082PE.getD 8 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 0 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 1 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 2 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 4 dflt).l.hi) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G033082Xp * (q11EdgeS005G033082FE.getD 3 dflt).l.lo) + (q11EdgeS005G033082Yp * (q11EdgeS005G033082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G033082FS48.d.lo)) = q11EdgeS005G033082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G033082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G033082C q11LiteralS005G033082S = q11EdgeS005G033082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G033082C q11LiteralS005G033082S q11EdgeS005G033082X q11EdgeS005G033082Y q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 q11EdgeS005G033082W
    q11EdgeS005G033082X_exact q11EdgeS005G033082Y_exact q11EdgeS005G033082PE_exact q11EdgeS005G033082FE_exact q11EdgeS005G033082E0_exact q11EdgeS005G033082E2_exact q11LiteralS005G033082FS48_exact q11EdgeS005G033082WCore_exact
theorem q11EdgeS005G033082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G033082C q11LiteralS005G033082S = (q11EdgeS005G033082W, q11EdgeS005G033082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G033082C q11LiteralS005G033082S q11EdgeS005G033082X q11EdgeS005G033082Y q11EdgeS005G033082Xp q11EdgeS005G033082Yp q11EdgeS005G033082PE q11EdgeS005G033082FE q11EdgeS005G033082E0 q11EdgeS005G033082E2 q11LiteralS005G033082FS48 q11EdgeS005G033082W q11EdgeS005G033082D
    q11EdgeS005G033082X_exact q11EdgeS005G033082Y_exact q11EdgeS005G033082Xp_exact q11EdgeS005G033082Yp_exact q11EdgeS005G033082PE_exact q11EdgeS005G033082FE_exact q11EdgeS005G033082E0_exact q11EdgeS005G033082E2_exact q11LiteralS005G033082FS48_exact q11EdgeS005G033082WCore_exact q11EdgeS005G033082DCore_exact
def q11EdgeS005G033082TAtanMagnitude : Rat := ((6214987771 : Rat) / 1000000000)
def q11EdgeS005G033082TAtanReduced : Rat := ((1000000000 : Rat) / 6214987771)
def q11EdgeS005G033082TAtanRatio : Rat := ((-2214987771 : Rat) / 25859951084)
def q11EdgeS005G033082TAtanDown : Rat := ((-94176698235 : Rat) / 1099511627776)
def q11EdgeS005G033082TAtanUp : Rat := ((-47088349117 : Rat) / 549755813888)
def q11EdgeS005G033082TAtanIndex : Nat := 1
theorem q11EdgeS005G033082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G033082T = q11EdgeS005G033082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G033082T = N3.frac (6214987771) (1000000000) := by simp only [q11LiteralS005G033082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (6214987771 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G033082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G033082TAtanMagnitude = N3.frac (6214987771) (1000000000) := by simp only [q11EdgeS005G033082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6214987771 : Int) * 1000000000 = (6214987771 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G033082T = q11EdgeS005G033082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G033082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082TAtanMagnitude = q11EdgeS005G033082TAtanReduced := by
  have hBridge1 : q11EdgeS005G033082TAtanMagnitude = N3.frac (6214987771) (1000000000) := by simp only [q11EdgeS005G033082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G033082TAtanReduced = N3.frac (1000000000) (6214987771) := by simp only [q11EdgeS005G033082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (6214987771 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G033082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (6214987771 : Int) = (1000000000 : Int) * 1 * (6214987771 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G033082TAtanMagnitude) = N3.frac (1000000000) (6214987771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G033082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G033082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G033082TAtanMagnitude) = N3.frac (1000000000) (6214987771) := hBridge14.trans hBridge13
  have hInt16 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 6214987771 = (1000000000 : Int) * 6214987771 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G033082TAtanMagnitude) = q11EdgeS005G033082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G033082TAtanIndex_exact : atIdx q11EdgeS005G033082TAtanReduced = q11EdgeS005G033082TAtanIndex := by
  have hBridge1 : q11EdgeS005G033082TAtanReduced = N3.frac (1000000000) (6214987771) := by simp only [q11EdgeS005G033082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (6214987771 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 6214987771 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (6214987771 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (1000000000 : Int) * 8 < (3 : Int) * 6214987771 := by decide +kernel
  have hBridge33 : q11EdgeS005G033082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G033082TAtanIndex]
theorem q11EdgeS005G033082TAtanRatio_exact : (q11EdgeS005G033082TAtanReduced - (q11EdgeS005G033082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082TAtanReduced * ((q11EdgeS005G033082TAtanIndex : Rat) / 4)) = q11EdgeS005G033082TAtanRatio := by
  have hBridge1 : q11EdgeS005G033082TAtanReduced = N3.frac (1000000000) (6214987771) := by simp only [q11EdgeS005G033082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G033082TAtanRatio = N3.frac (-2214987771) (25859951084) := by simp only [q11EdgeS005G033082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G033082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G033082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (24859951084 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 4 - (1 : Int) * 6214987771) * (24859951084 : Int) = (-2214987771 : Int) * 6214987771 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G033082TAtanReduced - ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-2214987771) (24859951084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (6214987771 : Int) = (250000000 : Int) * 6214987771 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082TAtanReduced * ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (250000000) (6214987771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6214987771 + (250000000 : Int) * 1) * (6214987771 : Int) = (6464987771 : Int) * 1 * 6214987771 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G033082TAtanReduced * ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (6464987771) (6214987771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24859951084 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6214987771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25859951084 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6464987771 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-2214987771 : Int) * 6214987771 * (25859951084 : Int) = (-2214987771 : Int) * 24859951084 * (6464987771 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G033082TAtanReduced - ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082TAtanReduced * ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2214987771) (25859951084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (25859951084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (25859951084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2214987771 : Int) * 25859951084 = (-2214987771 : Int) * 25859951084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082TAtanReduced - ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082TAtanReduced * ((q11EdgeS005G033082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082TAtanDown_exact : rdn q11EdgeS005G033082TAtanRatio = q11EdgeS005G033082TAtanDown := by
  have hBridge1 : q11EdgeS005G033082TAtanRatio = N3.frac (-2214987771) (25859951084) := by simp only [q11EdgeS005G033082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (25859951084 : Nat) := by decide +kernel
  have hInt3 : (-94176698235 : Int) * 25859951084 ≤ (-2214987771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2214987771 : Int) * 1099511627776 < ((-94176698235 : Int)+1) * 25859951084 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G033082TAtanRatio * (1099511627776 : Rat)⌋ = (-94176698235 : Int) := N3.floor_mul (-94176698235 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G033082TAtanRatio) = N3.frac (-94176698235) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-94176698235 : Int) * 1099511627776 = (-94176698235 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G033082TAtanRatio) = q11EdgeS005G033082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G033082TAtanUp_exact : rup q11EdgeS005G033082TAtanRatio = q11EdgeS005G033082TAtanUp := by
  have hBridge1 : q11EdgeS005G033082TAtanRatio = N3.frac (-2214987771) (25859951084) := by simp only [q11EdgeS005G033082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G033082TAtanRatio) = N3.frac (2214987771) (25859951084) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2214987771) (25859951084))
  have hInt3 : 0 < (25859951084 : Nat) := by decide +kernel
  have hInt4 : (94176698234 : Int) * 25859951084 ≤ (2214987771 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (2214987771 : Int) * 1099511627776 < ((94176698234 : Int)+1) * 25859951084 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G033082TAtanRatio) * (1099511627776 : Rat)⌋ = (94176698234 : Int) := N3.floor_mul (94176698234 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G033082TAtanRatio) = N3.frac (-94176698234) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082TAtanUp = N3.frac (-47088349117) (549755813888) := by simp only [q11EdgeS005G033082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-94176698234 : Int) * 549755813888 = (-47088349117 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G033082TAtanRatio) = q11EdgeS005G033082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G033082TAtanH0 : Rat := ((198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G033082TAtanH1 : Rat := ((163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G033082TAtanH2 : Rat := ((135338334343515960374215406004586162482498703830664381417953321817991047877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G033082TAtanH3 : Rat := ((15985333714122343133551041407776525697132431468311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082TAtanH4 : Rat := ((13218360761346904652730911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082TAtanP1 : Rat := ((8869250490446252115225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082TAtanP2 : Rat := ((78663604262281083683444876370842786676800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082TAtanP3 : Rat := ((697687210683506389770389733917329317841356629984011977341852015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082TAtanP4 : Rat := ((6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082TAtanP5 : Rat := ((54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082TAtanP6 : Rat := ((486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082TAtanH6_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 6 0 = q11EdgeS005G033082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G033082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G033082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G033082TAtanH5_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 5 1 = q11EdgeS005G033082TAtanH5 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-8869250490446252115225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH6)) = q11EdgeS005G033082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 5 0 q11EdgeS005G033082TAtanH6 q11EdgeS005G033082TAtanH5
    q11EdgeS005G033082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_8537efbca3754f44 : q11EdgeS005G033082TAtanH4 = N3.frac (13218360761346904652730911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanH4_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 4 2 = q11EdgeS005G033082TAtanH4 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8869250490446252115225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8869250490446252115225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH5) = N3.frac (-8869250490446252115225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8869250490446252115225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218360761346904652730911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH5)) = N3.frac (13218360761346904652730911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH4 = N3.frac (13218360761346904652730911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8537efbca3754f44
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13218360761346904652730911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218360761346904652730911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH5)) = q11EdgeS005G033082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 4 1 q11EdgeS005G033082TAtanH5 q11EdgeS005G033082TAtanH4
    q11EdgeS005G033082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b27d5ad002b47cdd : q11EdgeS005G033082TAtanH3 = N3.frac (15985333714122343133551041407776525697132431468311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanH3_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 3 3 = q11EdgeS005G033082TAtanH3 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH4 = N3.frac (13218360761346904652730911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8537efbca3754f44
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8869250490446252115225 : Int) * (13218360761346904652730911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13026328073941280955641678871798217011832357775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH4) = N3.frac (-13026328073941280955641678871798217011832357775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13026328073941280955641678871798217011832357775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15985333714122343133551041407776525697132431468311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH4)) = N3.frac (15985333714122343133551041407776525697132431468311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH3 = N3.frac (15985333714122343133551041407776525697132431468311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b27d5ad002b47cdd
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (15985333714122343133551041407776525697132431468311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15985333714122343133551041407776525697132431468311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH4)) = q11EdgeS005G033082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 3 2 q11EdgeS005G033082TAtanH4 q11EdgeS005G033082TAtanH3
    q11EdgeS005G033082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fb398100a306b7fc : q11EdgeS005G033082TAtanH2 = N3.frac (135338334343515960374215406004586162482498703830664381417953321817991047877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanH2_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 2 4 = q11EdgeS005G033082TAtanH2 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH3 = N3.frac (15985333714122343133551041407776525697132431468311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b27d5ad002b47cdd
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-8869250490446252115225 : Int) * (15985333714122343133551041407776525697132431468311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-141777928883926600739700310523712647243511245751655671482071136308134975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH3) = N3.frac (-141777928883926600739700310523712647243511245751655671482071136308134975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-141777928883926600739700310523712647243511245751655671482071136308134975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135338334343515960374215406004586162482498703830664381417953321817991047877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH3)) = N3.frac (135338334343515960374215406004586162482498703830664381417953321817991047877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH2 = N3.frac (135338334343515960374215406004586162482498703830664381417953321817991047877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb398100a306b7fc
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135338334343515960374215406004586162482498703830664381417953321817991047877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135338334343515960374215406004586162482498703830664381417953321817991047877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH3)) = q11EdgeS005G033082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 2 3 q11EdgeS005G033082TAtanH3 q11EdgeS005G033082TAtanH2
    q11EdgeS005G033082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c5ab62aebc78cda7 : q11EdgeS005G033082TAtanH1 = N3.frac (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanH1_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 1 5 = q11EdgeS005G033082TAtanH1 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH2 = N3.frac (135338334343515960374215406004586162482498703830664381417953321817991047877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb398100a306b7fc
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-8869250490446252115225 : Int) * (135338334343515960374215406004586162482498703830664381417953321817991047877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-240069917650481555568730566430453134264889997286613105108896836951234529370057871461045099125465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH2) = N3.frac (-240069917650481555568730566430453134264889997286613105108896836951234529370057871461045099125465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-240069917650481555568730566430453134264889997286613105108896836951234529370057871461045099125465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH2)) = N3.frac (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH1 = N3.frac (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5ab62aebc78cda7
  have hInt23 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt24 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt25 : (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH2)) = q11EdgeS005G033082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 1 4 q11EdgeS005G033082TAtanH2 q11EdgeS005G033082TAtanH1
    q11EdgeS005G033082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_bd25f952978dd493 : q11EdgeS005G033082TAtanH0 = N3.frac (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanH0_exact : hsum (-q11EdgeS005G033082TAtanDown ^ 2) 0 6 = q11EdgeS005G033082TAtanH0 := by
  have hBridge1 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (-8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082TAtanH1 = N3.frac (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5ab62aebc78cda7
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-8869250490446252115225 : Int) * (163750792012958631677710479675764153421613578229602423970595513291457215296999148737384945396739957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-484115597457298522554271672979668750299846843645393703941311031419907970198717526572502801665913842647731754210175181775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH1) = N3.frac (-484115597457298522554271672979668750299846843645393703941311031419907970198717526572502801665913842647731754210175181775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-484115597457298522554271672979668750299846843645393703941311031419907970198717526572502801665913842647731754210175181775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH1)) = N3.frac (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082TAtanH0 = N3.frac (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd25f952978dd493
  have hInt23 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G033082TAtanDown ^ 2)) * q11EdgeS005G033082TAtanH1)) = q11EdgeS005G033082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G033082TAtanDown ^ 2) 0 5 q11EdgeS005G033082TAtanH1 q11EdgeS005G033082TAtanH0
    q11EdgeS005G033082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G033082TAtanP0_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G033082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_9f2f752bb920d17b : q11EdgeS005G033082TAtanP1 = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP1_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082TAtanP1 := by
  have hBridge1 : q11EdgeS005G033082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP0 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP1 = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f2f752bb920d17b
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8869250490446252115225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8869250490446252115225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP0 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 0 q11EdgeS005G033082TAtanP0 q11EdgeS005G033082TAtanP1 q11EdgeS005G033082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad2051755fd6ab43 : q11EdgeS005G033082TAtanP2 = N3.frac (78663604262281083683444876370842786676800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP2_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082TAtanP2 := by
  have hBridge1 : q11EdgeS005G033082TAtanP1 = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f2f752bb920d17b
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8869250490446252115225 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78663604262281083683444876370842786676800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP1 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (78663604262281083683444876370842786676800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP2 = N3.frac (78663604262281083683444876370842786676800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad2051755fd6ab43
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78663604262281083683444876370842786676800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78663604262281083683444876370842786676800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP1 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 1 q11EdgeS005G033082TAtanP1 q11EdgeS005G033082TAtanP2 q11EdgeS005G033082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc1536595fce2a3d : q11EdgeS005G033082TAtanP3 = N3.frac (697687210683506389770389733917329317841356629984011977341852015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP3_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082TAtanP3 := by
  have hBridge1 : q11EdgeS005G033082TAtanP2 = N3.frac (78663604262281083683444876370842786676800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad2051755fd6ab43
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (78663604262281083683444876370842786676800625 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (697687210683506389770389733917329317841356629984011977341852015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP2 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (697687210683506389770389733917329317841356629984011977341852015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP3 = N3.frac (697687210683506389770389733917329317841356629984011977341852015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1536595fce2a3d
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697687210683506389770389733917329317841356629984011977341852015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (697687210683506389770389733917329317841356629984011977341852015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP2 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 2 q11EdgeS005G033082TAtanP2 q11EdgeS005G033082TAtanP3 q11EdgeS005G033082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_f69080a9a175797b : q11EdgeS005G033082TAtanP4 = N3.frac (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP4_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082TAtanP4 := by
  have hBridge1 : q11EdgeS005G033082TAtanP3 = N3.frac (697687210683506389770389733917329317841356629984011977341852015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1536595fce2a3d
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (697687210683506389770389733917329317841356629984011977341852015625 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP3 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP4 = N3.frac (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f69080a9a175797b
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP3 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 3 q11EdgeS005G033082TAtanP3 q11EdgeS005G033082TAtanP4 q11EdgeS005G033082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_11ab9fbe9fd7c22c : q11EdgeS005G033082TAtanP5 = N3.frac (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP5_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082TAtanP5 := by
  have hBridge1 : q11EdgeS005G033082TAtanP4 = N3.frac (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f69080a9a175797b
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6187962635532766675922105079492082392589051166120058649319032889910055141141586000390625 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP4 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP5 = N3.frac (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ab9fbe9fd7c22c
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP4 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 4 q11EdgeS005G033082TAtanP4 q11EdgeS005G033082TAtanP5 q11EdgeS005G033082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3261f854d6b4b8d : q11EdgeS005G033082TAtanP6 = N3.frac (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanP6_exact : (q11EdgeS005G033082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082TAtanP6 := by
  have hBridge1 : q11EdgeS005G033082TAtanP5 = N3.frac (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11ab9fbe9fd7c22c
  have hBridge2 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-94176698235 : Int) * (-94176698235 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8869250490446252115225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G033082TAtanDown ^ 2) = (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanDown) := pow_two q11EdgeS005G033082TAtanDown
  have hBridge9 : (q11EdgeS005G033082TAtanDown ^ 2) = N3.frac (8869250490446252115225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (54882590640062073666517564552043272180648872960078244521358399653720547549470737460072509646541814082509765625 : Int) * (8869250490446252115225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G033082TAtanP5 * (q11EdgeS005G033082TAtanDown ^ 2)) = N3.frac (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G033082TAtanP6 = N3.frac (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c3261f854d6b4b8d
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082TAtanP5 * (q11EdgeS005G033082TAtanDown ^ 2)) = q11EdgeS005G033082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082TAtanDown ^ 2) 5 q11EdgeS005G033082TAtanP5 q11EdgeS005G033082TAtanP6 q11EdgeS005G033082TAtanP5_exact hBridge19
def q11EdgeS005G033082TAtanSeries : QI := ⟨((-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735 : Rat) / (1001 * 2 ^ 520)), ((-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G033082TAtanShifted : QI := ⟨((261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461 : Rat) / (477313995361328125 * 2 ^ 520)), ((261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082TAtanPositive : QI := ⟨((2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082TAtanValue : QI := ⟨((1551699336017 : Rat) / 1099511627776), ((1551699336019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6b40ac64d3f1fdf : q11EdgeS005G033082TAtanSeries.lo = N3.frac (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_e2ed586d0a86b576 : q11EdgeS005G033082TAtanSeries.hi = N3.frac (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G033082TAtanSeries_exact : atser q11EdgeS005G033082TAtanRatio = q11EdgeS005G033082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G033082TAtanRatio q11EdgeS005G033082TAtanDown q11EdgeS005G033082TAtanUp q11EdgeS005G033082TAtanH0 q11EdgeS005G033082TAtanP6 q11EdgeS005G033082TAtanSeries
    q11EdgeS005G033082TAtanDown_exact q11EdgeS005G033082TAtanUp_exact q11EdgeS005G033082TAtanH0_exact q11EdgeS005G033082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G033082TAtanSeries.lo = N3.frac (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b40ac64d3f1fdf
      have hBridge3 : q11EdgeS005G033082TAtanSeries.hi = N3.frac (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ed586d0a86b576
      have hBridge4 : q11EdgeS005G033082TAtanDown = N3.frac (-94176698235) (1099511627776) := by simp only [q11EdgeS005G033082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G033082TAtanUp = N3.frac (-47088349117) (549755813888) := by simp only [q11EdgeS005G033082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G033082TAtanH0 = N3.frac (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd25f952978dd493
      have hBridge7 : q11EdgeS005G033082TAtanP6 = N3.frac (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c3261f854d6b4b8d
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-94176698235 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G033082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G033082TAtanDown) = N3.frac (94176698235) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94176698235) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
      have hInt15 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
      have hInt16 : (-94176698235 : Int) * (198349125015234662880951504571252245573087499204204816784019459422209958925098054459910189400904699177916812487691381808177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-18679865691736044623851325575676045787402776049805199673402063800373294758500704442656557812410697290472124225586390916358853984467595 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) = N3.frac (-18679865691736044623851325575676045787402776049805199673402063800373294758500704442656557812410697290472124225586390916358853984467595) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (94176698235 : Int) * (486767443951331432659332492995799656730388174825466678530845025193537750212005339343405968538918712768432140840045081836875244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) = N3.frac (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt36 : ((-18679865691736044623851325575676045787402776049805199673402063800373294758500704442656557812410697290472124225586390916358853984467595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) - (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt41 : ((-18679865691736044623851325575676045787402776049805199673402063800373294758500704442656557812410697290472124225586390916358853984467595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45842150679626816360028179749395675394414353894950399177047145077202777173796834117552716936187651465587275161967945075947279362773592529296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293573435241747936416168983293527371362769299125631012631817722976198779766344875801346327843968417469476856863835271483107219984165588545385270040750182907985 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) + (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-293573435241747936416168983293527371362769299125631012631817722976198779766344875801346327843968417469476856863835271483107219984165588545385270040750182907985) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-47088349117 : Int) * 1099511627776 - (-94176698235 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G033082TAtanUp - q11EdgeS005G033082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt51 : ((-293573435241747936416168983293527371362769299125631012631817722976198779766344875801346327843968417469476856863835271483107219984165588545385270040750182907985 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) + (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G033082TAtanUp - q11EdgeS005G033082TAtanDown)) = N3.frac (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt55 : (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) - (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G033082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt59 : (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G033082TAtanDown * q11EdgeS005G033082TAtanH0) + (((-q11EdgeS005G033082TAtanDown) * q11EdgeS005G033082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G033082TAtanUp - q11EdgeS005G033082TAtanDown)) = q11EdgeS005G033082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_036f4dc89350f700 : q11EdgeS005G033082TAtanShifted.lo = N3.frac (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_63135c1056d1ead1 : q11EdgeS005G033082TAtanShifted.hi = N3.frac (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G033082TAtanShifted_exact : atanS q11EdgeS005G033082TAtanReduced = q11EdgeS005G033082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G033082TAtanReduced q11EdgeS005G033082TAtanRatio q11EdgeS005G033082TAtanIndex q11EdgeS005G033082TAtanSeries q11EdgeS005G033082TAtanShifted
    q11EdgeS005G033082TAtanIndex_exact q11EdgeS005G033082TAtanRatio_exact q11EdgeS005G033082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G033082TAtanShifted.lo = N3.frac (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_036f4dc89350f700
      have hBridge3 : q11EdgeS005G033082TAtanShifted.hi = N3.frac (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63135c1056d1ead1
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
      have hBridge22 : q11EdgeS005G033082TAtanSeries.lo = N3.frac (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b40ac64d3f1fdf
      have hBridge23 : q11EdgeS005G033082TAtanSeries.hi = N3.frac (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ed586d0a86b576
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((61244665781716038543 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-293573435241754996107373645823246815702450706059641752442317545337672045026686765029031092556422520587885029762160971923482163047707284426407137173999694626735 : Int) * 250000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461 : Int) * 250000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G033082TAtanSeries.lo) = N3.frac (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
      have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((122489331563432077087 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-293573435238623066117302675069914392535746339653576665891010086854188763649759878690787742458227991060310301400704284725054691954647245121730302467158586441809 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587 : Int) * 500000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G033082TAtanSeries.hi) = N3.frac (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G033082TAtanSeries.lo) = q11EdgeS005G033082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G033082TAtanSeries.hi) = q11EdgeS005G033082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G033082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_9b050cc6d8211253 : q11EdgeS005G033082TAtanPositive.lo = N3.frac (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70ea028778e8e148 : q11EdgeS005G033082TAtanPositive.hi = N3.frac (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082TAtanPositive_exact : atanP q11EdgeS005G033082TAtanMagnitude = q11EdgeS005G033082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082TAtanMagnitude q11EdgeS005G033082TAtanReduced q11EdgeS005G033082TAtanShifted q11EdgeS005G033082TAtanPositive q11EdgeS005G033082TAtanReduced_exact q11EdgeS005G033082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G033082TAtanMagnitude = N3.frac (6214987771) (1000000000) := by simp only [q11EdgeS005G033082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082TAtanShifted.lo = N3.frac (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_036f4dc89350f700
  have hBridge3 : q11EdgeS005G033082TAtanShifted.hi = N3.frac (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63135c1056d1ead1
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (6214987771 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (261369660351608040754002356988588402620748502830178583434632017001205522490594761890324549795318098246591624206438925263518806078911221579578715875655373825484510409127486587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082TAtanShifted.hi) = N3.frac (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (261369660350114620154569109798531046982529981184658582422881717919914929299576302445855060304439238137381890929233075039996741535777051217310270948044583312740376172639427461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082TAtanShifted.lo) = N3.frac (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082TAtanPositive.lo = N3.frac (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b050cc6d8211253
  have hBridge46 : q11EdgeS005G033082TAtanPositive.hi = N3.frac (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ea028778e8e148
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082TAtanShifted.hi) = q11EdgeS005G033082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082TAtanShifted.lo) = q11EdgeS005G033082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082TAtanValue_exact : atanI q11LiteralS005G033082T = q11EdgeS005G033082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G033082T q11EdgeS005G033082TAtanMagnitude q11EdgeS005G033082TAtanPositive q11EdgeS005G033082TAtanValue q11EdgeS005G033082TAtanMagnitude_exact q11EdgeS005G033082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G033082T = N3.frac (6214987771) (1000000000) := by simp only [q11LiteralS005G033082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082TAtanPositive.lo = N3.frac (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b050cc6d8211253
  have hBridge3 : q11EdgeS005G033082TAtanPositive.hi = N3.frac (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ea028778e8e148
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (6214987771 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G033082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (1551699336017 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132536443903764659940616903270996516714743108407486388047739211504915030772237496530130264156189094597613613126417560579471119364981419975017411041748356630328577462766665728 rfl
  have hInt11 : (2312116226144002729242994157218678092593632920940035478552899352629085272418816532843964999949113829696372467571100307448728884527725677910099481010857397746013814005555403653 : Int) * 1099511627776 < ((1551699336017 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1505795555348254346000984539991216858969686235637067539088648118227199934328302118188946417052925936056405172279426254960642117536234219248173517016734331369671422537233334271 rfl
  have hBridge12 : (rdn q11EdgeS005G033082TAtanPositive.lo) = N3.frac (1551699336017) 1099511627776 := root129_rdn_cert (1551699336017 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1551699336019 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136237767895630351667835758975259324675635816214804337476446447573841169093085789199313282830380482126983740029514037801252134285502223632476834210101422979257458715938258943 rfl
  have hInt15 : (2312116226145496149850619064404995543261559449801866546443071798430598635245516928937095064265495387879177584254351732825521042997889067350068492122974266454873902882335876219 : Int) * 1099511627776 ≤ (1551699336019 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1502094231356388654273765684286954051008793527829749589659940882158273796007453825519763398378734548527035045376329777738861102615713415590714093848381265020742541284061741056 rfl
  have hBridge16 : (rup q11EdgeS005G033082TAtanPositive.hi) = N3.frac (1551699336019) 1099511627776 := root129_rup_cert (1551699336019 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G033082TAtanValue.lo = N3.frac (1551699336017) (1099511627776) := by simp only [q11EdgeS005G033082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G033082TAtanValue.hi = N3.frac (1551699336019) (1099511627776) := by simp only [q11EdgeS005G033082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1551699336017 : Int) * 1099511627776 = (1551699336017 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G033082TAtanPositive.lo) = q11EdgeS005G033082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1551699336019 : Int) * 1099511627776 = (1551699336019 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G033082TAtanPositive.hi) = q11EdgeS005G033082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G033082T : QI := ⟨((1551699336017 : Rat) / 549755813888), ((1551699336019 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082T_exact : smul 2 (atanI q11LiteralS005G033082T) = q11EdgeS005G033082T := by
  exact q11TFromAtan082_exact q11LiteralS005G033082T q11EdgeS005G033082TAtanValue q11EdgeS005G033082T q11EdgeS005G033082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G033082TAtanValue.lo = N3.frac (1551699336017) (1099511627776) := by simp only [q11EdgeS005G033082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G033082TAtanValue.hi = N3.frac (1551699336019) (1099511627776) := by simp only [q11EdgeS005G033082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G033082T.lo = N3.frac (1551699336017) (549755813888) := by simp only [q11EdgeS005G033082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G033082T.hi = N3.frac (1551699336019) (549755813888) := by simp only [q11EdgeS005G033082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1551699336017 : Int) * (549755813888 : Int) = (1551699336017 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G033082TAtanValue.lo) = N3.frac (1551699336017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1551699336017 : Int) * 549755813888 = (1551699336017 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G033082TAtanValue.lo) = q11EdgeS005G033082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1551699336019 : Int) * (549755813888 : Int) = (1551699336019 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G033082TAtanValue.hi) = N3.frac (1551699336019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1551699336019 : Int) * 549755813888 = (1551699336019 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G033082TAtanValue.hi) = q11EdgeS005G033082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
